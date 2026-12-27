import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s38741 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 974943) (lf 909808493555744788) (lf 90117)) (node (lf 15637749927) (lf 954870333855924252) (lf 972870983906623530) (lf 15637749927)) (node (lf 15369543813) (lf 7822203205952626606120) (lf 15369543813) (lf 15369543813)) (node (lf 7852564517) (lf 860288695038050342) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624369291) (lf 3195173) (lf 9002956945263654748180) (lf 13624369291)) (node (lf 855780147877691534) (lf 1080971125167358006) (lf 1062977062656868400) (lf 855780147877691534)) (node (lf 130855776895118) (lf 8855401020266358947884) (lf 130855776895118) (lf 130855776895118)) (node (lf 68727060930661) (lf 1044940129527726140) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 954848892909928580) (lf 3293515) (lf 1044936275599491108) (lf 954848892909928580)) (node (lf 135802102669491) (lf 1116978477548142616) (lf 9002956965054864048184) (lf 135802102669491)) (node (lf 121510330671253) (lf 7896161332227578953792) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 1098999268176199772) (lf 16577880243) (lf 16577880243))) (node (node (lf 270351) (lf 3309941) (lf 7305739406784581795878) (lf 270351)) (node (lf 4094124061) (lf 6420223628153316507676) (lf 9002956972751445442630) (lf 4094124061)) (node (lf 1567320846287716436) (lf 990868890211549196) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 141303956054201) (lf 8707709956493916209164) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1335431) (lf 8658067521) (lf 6936804515414115024916) (lf 1335431)) (node (lf 8633913991695816810658) (lf 1134999476013858856) (lf 846777889042399280) (lf 8633913991695816810658)) (node (lf 7047094343) (lf 7822347321140702724136) (lf 7047094343) (lf 7047094343)) (node (lf 15638257863) (lf 990885382885965866) (lf 15638257863) (lf 15638257863))) (node (node (lf 11611119757) (lf 3359023) (lf 972868784883023908) (lf 11611119757)) (node (lf 11216124835161333678124) (lf 1135014320964337722) (lf 891810588123512882) (lf 11216124835161333678124)) (node (lf 120410819158163) (lf 8043645202929371578414) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175177901) (lf 1062957271447494724) (lf 16175177901) (lf 16175177901))) (node (node (lf 84628054252200188107210772) (lf 3359063) (lf 972885277557686308) (lf 84628054252200188107210772)) (node (lf 35737953558553) (lf 963864884028997656) (lf 8560181066288524214332) (lf 35737953558553)) (node (lf 135804250415315) (lf 9150539936938691559502) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641205973) (lf 747674506507878412) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 4362346525) (lf 3473789) (lf 1062940778772955174) (lf 4362346525)) (node (lf 106115557187741) (lf 6715398554930970476572) (lf 8707908148962381332554) (lf 106115557187741)) (node (lf 14832803997) (lf 882786897200971796) (lf 14832803997) (lf 14832803997)) (node (lf 16846315739) (lf 972854491232206860) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1220741) (lf 3219847) (lf 7969840197942238478356) (lf 1220741)) (node (lf 26941055082509) (lf 981879287706239020) (lf 1062952873400696880) (lf 26941055082509)) (node (lf 15772278987) (lf 7822203208151649861676) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820840) (lf 12818448432) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892706439) (lf 3473719) (lf 1098971775351734308) (lf 13892706439)) (node (lf 4094107699) (lf 1080977173353726030) (lf 846777890384609336) (lf 4094107699)) (node (lf 51132995624981) (lf 8855274924974350483510) (lf 51132995624981) (lf 51132995624981)) (node (lf 16040911023) (lf 972888583004946506) (lf 16040911023) (lf 16040911023))) (node (node (lf 12550627467) (lf 3277149) (lf 115454224498724) (lf 12550627467)) (node (lf 136901614297257) (lf 981884780365135896) (lf 7969885260326791331908) (lf 136901614297257)) (node (lf 66526426882073) (lf 8855419057754612645974) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 6789167508031340363788) (lf 16712130775) (lf 16712130775))) (node (node (lf 56628540153895) (lf 100066497314840) (lf 6789203553321033809962) (lf 56628540153895)) (node (lf 516151) (lf 7822284264148849655836) (lf 9003074076237361938520) (lf 516151)) (node (lf 2097368) (lf 105014500835364) (lf 2097368) (lf 2097368)) (node (lf 114852675792889672658419804) (lf 846758097832935444) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13356032135) (lf 3408153) (lf 8117459186528457113620) (lf 13356032135)) (node (lf 129753983303820) (lf 954858789453594670) (lf 1098989367538040880) (lf 129753983303820)) (node (lf 120959836651660) (lf 7896071249239915102252) (lf 120959836651660) (lf 120959836651660)) (node (lf 7315742763) (lf 990896933328093234) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161240211) (lf 3178821) (lf 882803388063301668) (lf 14161240211)) (node (lf 4093943829) (lf 1117012567442522202) (lf 8117459206319666413624) (lf 4093943829)) (node (lf 121510599237843) (lf 9298239977124063477814) (lf 121510599237843) (lf 121510599237843)) (node (lf 1153054011731837160) (lf 990907373118521426) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 86322065875085) (lf 3244397) (lf 1098999263142838308) (lf 86322065875085)) (node (lf 138001394393267) (lf 981897974504865816) (lf 8117540277710028996676) (lf 138001394393267)) (node (lf 104576584825608357357895706) (lf 105012755988492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950812216) (lf 1062926485121531916) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8486322024707295297670) (lf 756694358065217564) (lf 846770193803214890) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 9298275991627431346204) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 12818448420) (lf 1892515) (lf 1892515)) (node (lf 139104664527069) (lf 7305658332095684329492) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 90119) (lf 2105591) (lf 990873288056373268) (lf 90119)) (node (lf 32438747504683) (lf 1080953531236483100) (lf 1098971775352045610) (lf 32438747504683)) (node (lf 6912860231) (lf 7084369471799921393704) (lf 6912860231) (lf 6912860231)) (node (lf 15638241477) (lf 1044940128051331110) (lf 15638241477) (lf 15638241477))) (node (node (lf 1206980094170578948) (lf 3326245) (lf 9003001981259928535060) (lf 1206980094170578948)) (node (lf 26941189365801) (lf 1135014320695902262) (lf 828760193340211250) (lf 26941189365801)) (node (lf 184725470322766) (lf 9150566939844758159404) (lf 184725470322766) (lf 184725470322766)) (node (lf 13429734148749317144620) (lf 891820491177246788) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 3691192343) (lf 3457359) (lf 891816085010481188) (lf 3691192343)) (node (lf 100617327796375) (lf 864783491727163416) (lf 9002983986652628320312) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 9298113881832055013440) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 1099005860212703327) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 778267) (lf 3408249) (lf 8707691956389057855526) (lf 778267)) (node (lf 68723570860061) (lf 8855193845887406506012) (lf 8707908146763358076998) (lf 68723570860061)) (node (lf 1567320846287667228) (lf 1062926485121916940) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 9445854497302812229816) (lf 7969876222341210996748) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 1597579) (lf 17249050873) (lf 828743700665794580) (lf 1597579)) (node (lf 1417261) (lf 819749701120606252) (lf 101160438923312) (lf 1417261)) (node (lf 7047159877) (lf 8855392010868080934952) (lf 7047159877) (lf 7047159877)) (node (lf 16577781959) (lf 1098983323848310826) (lf 16577781959) (lf 16577781959))) (node (node (lf 11611119757) (lf 3506479) (lf 93461709930532) (lf 11611119757)) (node (lf 3959840787) (lf 963877535526600768) (lf 9002920932959310135346) (lf 3959840787)) (node (lf 8929206034056162730178) (lf 8043735274921919152174) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 9298240007368016167084) (lf 909835982755938374) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1269787) (lf 3490135) (lf 909835981346619428) (lf 1269787)) (node (lf 4362543145) (lf 1135001672419213336) (lf 972880879511273532) (lf 4362543145)) (node (lf 118211661586583) (lf 8855419053356566134862) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863572) (lf 846753699786424332) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 352291) (lf 3383707) (lf 9002983976757023670310) (lf 352291)) (node (lf 106115557073053) (lf 8855220867485170778140) (lf 990910671452045392) (lf 106115557073053)) (node (lf 16980353237) (lf 945860935041040404) (lf 16980353237) (lf 16980353237)) (node (lf 16846119099) (lf 1098955282677628940) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 9002857866071852417044) (lf 13221666949)) (node (lf 59926672416781) (lf 1080958476085649452) (lf 945863679390810160) (lf 59926672416781)) (node (lf 8634058124478159274122) (lf 9297942734051098345516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803301) (lf 127556167467056) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1204243) (lf 3391803) (lf 107756703318052) (lf 1204243)) (node (lf 4094058533) (lf 981901280086278228) (lf 9002857885863061717048) (lf 4094058533)) (node (lf 51133264076869) (lf 8043645207327418089526) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129856716849) (lf 1044946171204460618) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1286173) (lf 3514795) (lf 129749620490276) (lf 1286173)) (node (lf 136352328261814) (lf 927843783054671896) (lf 7969903274725300846660) (lf 136352328261814)) (node (lf 8120901657) (lf 9298239996915272777818) (lf 8120901657) (lf 8120901657)) (node (lf 16577781975) (lf 7453250294686092181516) (lf 16577781975) (lf 16577781975))) (node (node (lf 88859811084653856798556166) (lf 107215269134360) (lf 8117369126630537445418) (lf 88859811084653856798556166)) (node (lf 1564855) (lf 9298023790048298139676) (lf 1564855) (lf 1564855)) (node (lf 876647) (lf 105015708942372) (lf 876647) (lf 876647)) (node (lf 114852565098911132447113276) (lf 81369229459476) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1138699) (lf 3522841) (lf 909808493958610964) (lf 1138699)) (node (lf 26941189349415) (lf 981880387217866798) (lf 127550328799280) (lf 26941189349415)) (node (lf 129757137633420) (lf 9298023798844391161900) (lf 129757137633420) (lf 129757137633420)) (node (lf 16846266603) (lf 1098983324385181746) (lf 16846266603) (lf 16846266603))) (node (node (lf 1946329107) (lf 3293509) (lf 972875381952888868) (lf 1946329107)) (node (lf 11363716799950966112292) (lf 1135039060579942512) (lf 909828285167910968) (lf 11363716799950966112292)) (node (lf 134705007206611) (lf 9150449853951027707962) (lf 134705007206611) (lf 134705007206611)) (node (lf 140753663525096) (lf 1098993765584724050) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 121506572230797) (lf 3285391) (lf 6936741474914936373286) (lf 121506572230797)) (node (lf 138001260109979) (lf 981901273039798296) (lf 8707908145663846449220) (lf 138001260109979)) (node (lf 138003542139083) (lf 765688908842614796) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554777) (lf 6936804511016068513804) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 57727112241189) (lf 774704902311346204) (lf 8707709972986590625834) (lf 57727112241189)) (node (lf 1597507) (lf 7084324435803647606824) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 118760074313764) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131228) (lf 6567806583544469602324) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2056431) (lf 6789203541226405904404) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 1135014318951071772) (lf 9003001993354556440618) (lf 90068884532266470469812234)) (node (lf 1035945575865442498) (lf 9150404808059149271080) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1099008067021611204) (lf 105014769352746) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 1206988891270258692) (lf 3309863) (lf 91262686642212) (lf 1206988891270258692)) (node (lf 62125695688745) (lf 927848738104918074) (lf 9002839868166017318962) (lf 62125695688745)) (node (lf 102157552558725185994768402) (lf 9298276000423524368428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104396091627) (lf 107764957970500) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429642899) (lf 3293521) (lf 972880879511109668) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 1116985074618007576) (lf 9003056044246666379320) (lf 9076653869361651826838)) (node (lf 1761367) (lf 8855419045659984740416) (lf 1761367) (lf 1761367)) (node (lf 8389599349) (lf 666609713886167052) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269911) (lf 3506553) (lf 7748515307749944885286) (lf 1269911)) (node (lf 35738221912093) (lf 7084324429206577840156) (lf 1044946171204337738) (lf 35738221912093)) (node (lf 14832853149) (lf 81370236092436) (lf 14832853149) (lf 14832853149)) (node (lf 8389615723) (lf 7969885229540465754124) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1089541) (lf 17249018097) (lf 8560117993903508357140) (lf 1089541)) (node (lf 59926672416811) (lf 864785697394393132) (lf 1044936275599491120) (lf 59926672416811)) (node (lf 1477237858288402500) (lf 9150566937645734903848) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 1908841) (lf 101161445556272) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 3277107) (lf 891806189405683748) (lf 9961593105863866925062)) (node (lf 133603213631667) (lf 1080971125838446656) (lf 1044932977064804402) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 8855419035764380090414) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7449731119) (lf 990900776048754758) (lf 7449731119) (lf 7449731119))) (node (node (lf 3959644179) (lf 3391835) (lf 990900775847247908) (lf 3959644179)) (node (lf 8120639529) (lf 963865983540641816) (lf 1098981670956695612) (lf 8120639529)) (node (lf 1108004270018969750) (lf 9298239990318203011150) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023543) (lf 76971182948364) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 3539327) (lf 882798990016774186) (lf 1466531)) (node (lf 864795044787617948) (lf 7822239228152575868956) (lf 1044956066809086032) (lf 864795044787617948)) (node (lf 778331) (lf 990896931314827284) (lf 778331) (lf 778331)) (node (lf 68727732084829) (lf 9002983962463372509196) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1171591) (lf 3195149) (lf 7748515297854340235284) (lf 1171591)) (node (lf 59927477723149) (lf 1135001675037114412) (lf 1098986069003108400) (lf 59927477723149)) (node (lf 15906611403) (lf 8855256905078282829868) (lf 15906611403) (lf 15906611403)) (node (lf 1117024664621465828) (lf 134148203995184) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5570453523) (lf 3350935) (lf 115454224236580) (lf 5570453523)) (node (lf 7852154917) (lf 981902379597906006) (lf 7969876246530466807864) (lf 7852154917)) (node (lf 48933972254741) (lf 8043735279319965663286) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926084153393) (lf 115461539381328) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 51129237020685) (lf 3309923) (lf 1062964968028782628) (lf 51129237020685)) (node (lf 1531963) (lf 954868679756480536) (lf 972885277557784644) (lf 1531963)) (node (lf 16711885015) (lf 105015709261880) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 8707628891700623392780) (lf 2039929) (lf 2039929))) (node (node (lf 127005338443943) (lf 117658683621400) (lf 828755795293700138) (lf 127005338443943)) (node (lf 35737953509409) (lf 8855392004271011168284) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892581) (lf 103360468844580) (lf 1892581) (lf 1892581)) (node (lf 139105067245757) (lf 1044916484390027284) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 5033517067) (lf 3490077) (lf 945837291111841812) (lf 5033517067)) (node (lf 61026049810471) (lf 1135002774548742190) (lf 1044950569250865200) (lf 61026049810471)) (node (lf 44535523139599) (lf 9150512896649229615148) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040943787) (lf 105015709139000) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704491029) (lf 3375433) (lf 846777889042399268) (lf 5704491029)) (node (lf 31339772796967) (lf 783712100156669976) (lf 945857082321141816) (lf 31339772796967)) (node (lf 134704470319253) (lf 9298239979323086733370) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852679251) (lf 1062968272133914712) (lf 7852679251) (lf 7852679251))) (node (node (lf 121508719730829) (lf 3457393) (lf 972868784883105830) (lf 121508719730829)) (node (lf 9224227824150619963546) (lf 981902372551442456) (lf 9002920943954426413126) (lf 9224227824150619963546)) (node (lf 1126020867820241050) (lf 846753702135431180) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 136905775325369) (lf 8560117989505461846028) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 31339370061861) (lf 819744752848519196) (lf 8707746001783609655338) (lf 31339370061861)) (node (lf 680003) (lf 8043555127638289121320) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 127556167467044) (lf 7315726437) (lf 7315726437)) (node (lf 9335178535360133824700) (lf 765693305882492948) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335429) (lf 1958079) (lf 801722102901522452) (lf 1335429)) (node (lf 102816082649227) (lf 819747502097350696) (lf 97861903990832) (lf 102816082649227)) (node (lf 5436399685) (lf 8043645199630836695080) (lf 5436399685) (lf 5436399685)) (node (lf 7986798631) (lf 882810541734133802) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537246859) (lf 3195179) (lf 882796790993436708) (lf 10537246859)) (node (lf 62126769446957) (lf 1080966176089964602) (lf 7305793456577180106802) (lf 62126769446957)) (node (lf 120410953392339) (lf 9150404811357684154414) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104396091621) (lf 990899676537126980) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 963870385950048390) (lf 3277139) (lf 1098981670956531748) (lf 963870385950048390)) (node (lf 3825655849) (lf 837764092583575576) (lf 7969876248729490063420) (lf 3825655849)) (node (lf 103366625961301253300994070) (lf 9298239982621621616704) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104933028083) (lf 7453151215494289850380) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1564823) (lf 3375485) (lf 9002902911963730853926) (lf 1564823)) (node (lf 8389107757) (lf 8043555121041219354652) (lf 8117513259410799607882) (lf 8389107757)) (node (lf 14832853149) (lf 860285395295158292) (lf 14832853149) (lf 14832853149)) (node (lf 16980599027) (lf 909804095912099852) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2483200005) (lf 17248952513) (lf 7305757411287486660628) (lf 2483200005)) (node (lf 33538124898317) (lf 954857689941966892) (lf 891816085010481200) (lf 33538124898317)) (node (lf 12175328513094792527882) (lf 6715398563727063498796) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121098345) (lf 107758515421232) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695887) (lf 3424565) (lf 972870983906312228) (lf 1695887)) (node (lf 1089973376620322978) (lf 1135014321366990912) (lf 9002983983354093436978) (lf 1089973376620322978)) (node (lf 64327403610195) (lf 9298239972726016966702) (lf 64327403610195) (lf 64327403610195)) (node (lf 16175194287) (lf 1098987173548294214) (lf 16175194287) (lf 16175194287))) (node (node (lf 12550643867) (lf 3539291) (lf 111056043720740) (lf 12550643867)) (node (lf 66524816023577) (lf 1135002771930857496) (lf 9003002003250161090620) (lf 66524816023577)) (node (lf 66526426882133) (lf 9150566961834990714964) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147447) (lf 1098955282677268492) (lf 8121147447) (lf 8121147447))) (node (node (lf 88255274378863047984037892) (lf 94568939094040) (lf 972870983906361386) (lf 88255274378863047984037892)) (node (lf 1135011022429847708) (lf 7084387479601361141788) (lf 1099005860212703312) (lf 1135011022429847708)) (node (lf 17181671640) (lf 1062954525352886292) (lf 17181671640) (lf 17181671640)) (node (lf 68727329366109) (lf 765693303332306964) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208351879) (lf 3326221) (lf 9002893894868871446548) (lf 11208351879)) (node (lf 130303739125901) (lf 837765199141748782) (lf 1062958370958917680) (lf 130303739125901)) (node (lf 14832672909) (lf 8855274919476792344620) (lf 14832672909) (lf 14832672909)) (node (lf 1117024664621465768) (lf 882803389875388466) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 14161191059) (lf 3473729) (lf 129749620228132) (lf 14161191059)) (node (lf 7852236857) (lf 1080983764853276707) (lf 7453376419664914595896) (lf 7852236857)) (node (lf 64327672045589) (lf 8855401025763917086774) (lf 64327672045589) (lf 64327672045589)) (node (lf 111225898279995991730552880) (lf 129755190755408) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 85837127663781805736280084) (lf 3260777) (lf 1062968266563715108) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 1116998268757737496) (lf 7969939303522319876164) (lf 94905178124558541550665754)) (node (lf 51133398278219) (lf 127556167467103) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528305946681) (lf 76971183046668) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6715398561535624495238) (lf 136350381572120) (lf 9002839863767970807850) (lf 6715398561535624495238)) (node (lf 96718788228421268288241696) (lf 8855419025868775440412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876131) (lf 108864469516324) (lf 1876131) (lf 1876131)) (node (lf 141304224719069) (lf 6567788569145960087572) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13624254603) (lf 3440927) (lf 1062930883168305172) (lf 13624254603)) (node (lf 96218744414351) (lf 927848737836482614) (lf 1062968266563715120) (lf 96218744414351)) (node (lf 131405532717255) (lf 8855392013067104190508) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224444023324234301610) (lf 1098979471933562936) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 85771907383428) (lf 3162443) (lf 101160438923300) (lf 85771907383428)) (node (lf 93696104730989123407855654) (lf 954848888546885656) (lf 1062950674377605176) (lf 93696104730989123407855654)) (node (lf 134704738771141) (lf 8043708263219759530048) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846332147) (lf 1044956072647655516) (lf 16846332147) (lf 16846332147))) (node (node (lf 990895282651873420) (lf 3178869) (lf 6936777503711955402790) (lf 990895282651873420)) (node (lf 35738222026797) (lf 1117012562409111576) (lf 1044943972181082182) (lf 35738222026797)) (node (lf 68725718605909) (lf 909804096918732812) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905641238713) (lf 7305757406889440149516) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10920724719606218145828) (lf 864780749122306076) (lf 909820588586516522) (lf 10920724719606218145828)) (node (lf 1728707) (lf 6715398561528040243240) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 134153237332004) (lf 7852630117) (lf 7852630117)) (node (lf 1056863) (lf 828743699055116308) (lf 1056863) (lf 1056863)))))) (node (node (node (node (node (lf 155653) (lf 909407) (lf 81369229557780) (lf 155653)) (node (lf 15637881001) (lf 963877533110681628) (lf 990885382684540970) (lf 15637881001)) (node (lf 1026937276495052932) (lf 8855220874082240544808) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 860290894061338662) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3227941) (lf 8117540251321749930004) (lf 13624500363)) (node (lf 1071961176664260774) (lf 1116992774085738550) (lf 1099005860212703280) (lf 1071961176664260774)) (node (lf 130855776862350) (lf 9150548925446248644652) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727060930605) (lf 1044938474623066172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 116558702747780) (lf 3342667) (lf 1062950674377408548) (lf 116558702747780)) (node (lf 101717107859607) (lf 1134992876326060056) (lf 8117540271112959230008) (lf 101717107859607)) (node (lf 134705007206549) (lf 8043735284817523802176) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846315731) (lf 1098999263142862940) (lf 16846315731) (lf 16846315731))) (node (node (lf 778273) (lf 3342709) (lf 828753596270444582) (lf 778273)) (node (lf 8389107771) (lf 7084306414808068325404) (lf 8117540278809540624454) (lf 8389107771)) (node (lf 1567303803656110108) (lf 1044940126306500620) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 136904835801273) (lf 9002857861673805905932) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1597575) (lf 8658034801) (lf 7231952420594004721684) (lf 1597575)) (node (lf 8633859947400709554314) (lf 1135014319756378152) (lf 882806686598234160) (lf 8633859947400709554314)) (node (lf 7047159879) (lf 8855364989270316662824) (lf 7047159879) (lf 7047159879)) (node (lf 15638257831) (lf 1044940128319766570) (lf 15638257831) (lf 15638257831))) (node (node (lf 1286285) (lf 3408175) (lf 990883183660941348) (lf 1286285)) (node (lf 11216124835161333661736) (lf 927847087293972544) (lf 7969885250431186681906) (lf 11216124835161333661736)) (node (lf 133604958691475) (lf 8855301942174068244526) (lf 133604958691475) (lf 133604958691475)) (node (lf 16980484325) (lf 1098986074036666436) (lf 16980484325) (lf 16980484325))) (node (node (lf 10330573028832560988180) (lf 3408215) (lf 1044942872669356068) (lf 10330573028832560988180)) (node (lf 66524816023607) (lf 981879282806915096) (lf 8707755018878469062716) (lf 66524816023607)) (node (lf 119311441748119) (lf 9298113889528636407886) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461525) (lf 765688905285795852) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 4362346521) (lf 3506557) (lf 1098969576328790054) (lf 4362346521)) (node (lf 139101174472891) (lf 7084333436405832597532) (lf 972892974139195472) (lf 139101174472891)) (node (lf 2072797) (lf 891794096455729172) (lf 2072797) (lf 2072797)) (node (lf 16846315707) (lf 990868890010124300) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1613957) (lf 3252619) (lf 8117414150532183326740) (lf 1613957)) (node (lf 59926672416805) (lf 981891932693938220) (lf 1098981670956531760) (lf 59926672416805)) (node (lf 13893197963) (lf 7895990184446622285868) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803303) (lf 115455096930352) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13892968591) (lf 3506487) (lf 97859890708516) (lf 13892968591)) (node (lf 3825623077) (lf 1117005970372755534) (lf 7969840217733447778360) (lf 3825623077)) (node (lf 64327135158341) (lf 7600923349557583544374) (lf 64327135158341) (lf 64327135158341)) (node (lf 16040714415) (lf 972888576562495562) (lf 16040714415) (lf 16040714415))) (node (node (lf 14698111115) (lf 3293533) (lf 118753162035236) (lf 14698111115)) (node (lf 136902151184553) (lf 1080963973643681816) (lf 8117459212916736180292) (lf 136902151184553)) (node (lf 8120901717) (lf 9150566962934502342742) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 6936741460621285212172) (lf 16712130743) (lf 16712130743))) (node (node (lf 56628003266567) (lf 107214597963800) (lf 6936777505910978658346) (lf 56628003266567)) (node (lf 516143) (lf 7896071240443822080028) (lf 8707908158857985982556) (lf 516143)) (node (lf 843877) (lf 105014769303588) (lf 843877) (lf 843877)) (node (lf 114852675792889672658419772) (lf 882786895388770324) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1384583) (lf 3424537) (lf 8560181044298291658772) (lf 1384583)) (node (lf 1062952877763674252) (lf 954870335063883822) (lf 115454224498736) (lf 1062952877763674252)) (node (lf 129755929673868) (lf 8043645201829859950636) (lf 129755929673868) (lf 129755929673868)) (node (lf 8255266891) (lf 1044940128856637490) (lf 8255266891) (lf 8255266891))) (node (node (lf 14161436819) (lf 3195205) (lf 891810587452260388) (lf 14161436819)) (node (lf 7852236837) (lf 1135026963804553306) (lf 8560181064089500958776) (lf 7852236837)) (node (lf 119311307530437) (lf 7600923351756606799930) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124990184) (lf 1044950569250971730) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 103914386186389) (lf 3260781) (lf 1062977062656868388) (lf 103914386186389)) (node (lf 103916399583387) (lf 1080977167783411736) (lf 8560262135479863541828) (lf 103916399583387)) (node (lf 121510733439179) (lf 76972189581324) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643491687329514818043960) (lf 1098955282677366796) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1384489) (lf 878294296783290396) (lf 7969840210036866383914) (lf 1384489)) (node (lf 1153027620231151800) (lf 6420241649148895789096) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 6375997476) (lf 1990891) (lf 1990891)) (node (lf 139104664527037) (lf 7748380189865518874644) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 155655) (lf 2105583) (lf 1044916484390125588) (lf 155655)) (node (lf 90067113590792198824411146) (lf 1080971123422527516) (lf 9002956957358282653738) (lf 90067113590792198824411146)) (node (lf 5302181895) (lf 7600878305864728363048) (lf 5302181895) (lf 5302181895)) (node (lf 16443613413) (lf 1062954526560845862) (lf 16443613413) (lf 16443613413))) (node (node (lf 1206988890263601156) (lf 3162407) (lf 8707908119275567382548) (lf 1206988890263601156)) (node (lf 35737416622125) (lf 864793393975787578) (lf 7969822200036403380274) (lf 35737416622125)) (node (lf 1728595) (lf 9298140892434703007788) (lf 1728595) (lf 1728595)) (node (lf 13429788193594314407980) (lf 891820484734795844) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5838675991) (lf 3490127) (lf 909830483788398628) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 927833887449874456) (lf 8707854095871248138296) (lf 7010591510958326464662)) (node (lf 9003002018649834406036) (lf 8043744292016778559552) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 1099008064269221996) (lf 2007157) (lf 2007157))) (node (node (lf 188431) (lf 3424633) (lf 9002839861568947552294) (lf 188431)) (node (lf 4362575917) (lf 9150341751067296202780) (lf 9003056051943247773766) (lf 4362575917)) (node (lf 14832853205) (lf 1098983321835044876) (lf 14832853205) (lf 14832853205)) (node (lf 9445854497302006923448) (lf 8560172032700990390284) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1335443) (lf 17249050865) (lf 7748461254658811691028) (lf 1335443)) (node (lf 26941055131685) (lf 878301994438541356) (lf 945857082320945200) (lf 26941055131685)) (node (lf 7047159889) (lf 9150539916047970631720) (lf 7047159889) (lf 7047159889)) (node (lf 16577781927) (lf 1098971775352168490) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3178801) (lf 828755793682972708) (lf 1171471)) (node (lf 7718002739) (lf 981890282822516800) (lf 945853783786258482) (lf 7718002739)) (node (lf 8043744303020015894674) (lf 8855392014166615818286) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1957999) (lf 108864469598278) (lf 1957999) (lf 1957999))) (node (node (lf 1946378259) (lf 3539287) (lf 108857020432420) (lf 1946378259)) (node (lf 4362543129) (lf 819750793317302296) (lf 990895278289190972) (lf 4362543129)) (node (lf 1108004270019068102) (lf 9150566958536455831630) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1117027414004498644) (lf 882782497342259212) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 417827) (lf 3408255) (lf 8707908129171172032550) (lf 417827)) (node (lf 139101174472877) (lf 9150368772665060474908) (lf 1044953867785797712) (lf 139101174472877)) (node (lf 14832803997) (lf 945837291984273428) (lf 14832803997) (lf 14832803997)) (node (lf 9298289549712696230074) (lf 7969939272735994298380) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1105927) (lf 3326211) (lf 7305793440084505690132) (lf 1105927)) (node (lf 33538124849165) (lf 1080971124496269356) (lf 972885277557686320) (lf 33538124849165)) (node (lf 14832722117) (lf 7084369473998944649260) (lf 14832722117) (lf 14832722117)) (node (lf 132506789388457) (lf 129755190755376) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3422724115) (lf 3440955) (lf 108856349163556) (lf 3422724115)) (node (lf 4094058517) (lf 1080980471888609364) (lf 7305793459875714990136) (lf 4094058517)) (node (lf 64327672078421) (lf 8855301946572114755638) (lf 64327672078421) (lf 64327672078421)) (node (lf 62129722695761) (lf 1062960575552520266) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 51129237069837) (lf 3162467) (lf 134148203872292) (lf 51129237069837)) (node (lf 136351858475176) (lf 954865381221548056) (lf 8117477227315245695044) (lf 136351858475176)) (node (lf 12691900403601495457816) (lf 9298276025712291807322) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16577781943) (lf 765688907835981836) (lf 16577781943) (lf 16577781943))) (node (node (lf 88859811120682653817520134) (lf 113262784528408) (lf 9002812842170206535722) (lf 88859811120682653817520134)) (node (lf 1564847) (lf 7896134290838605381660) (lf 1564847) (lf 1564847)) (node (lf 942183) (lf 101161445556260) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 945837291111481364) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1812045835) (lf 3375389) (lf 7748542319452104507412) (lf 1812045835)) (node (lf 61026184060971) (lf 1080959579020197934) (lf 129749620490288) (lf 61026184060971)) (node (lf 1695823) (lf 7822347323339725979692) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 1098976173398679602) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946361877) (lf 3342661) (lf 1044932977064558628) (lf 1946361877)) (node (lf 11363716799950966112276) (lf 1135043456478969976) (lf 7969903268128231079992) (lf 11363716799950966112276)) (node (lf 121510330785941) (lf 9298023806540972556346) (lf 121510330785941) (lf 121510330785941)) (node (lf 1990771) (lf 990910678095855704) (lf 1990771) (lf 1990771))) (node (node (lf 103914386137229) (lf 3375473) (lf 828753594659766310) (lf 103914386137229)) (node (lf 7010609527555859234970) (lf 1080980466318344216) (lf 9003056050843736145988) (lf 7010609527555859234970)) (node (lf 120410684874907) (lf 105012756086796) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775554745) (lf 7305739392490930634764) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31339370061863) (lf 878296495806578716) (lf 9002857878166480322602) (lf 31339370061863)) (node (lf 565315) (lf 7600833269868454576168) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 118753631862820) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345131196) (lf 6789167512429386874900) (lf 9445872513900345131196) (lf 9445872513900345131196))))) (node (node (node (node (lf 1106053) (lf 2056383) (lf 6936777493816350752788) (lf 1106053)) (node (lf 102816082665643) (lf 774711505823563816) (lf 8707908131370195288106) (lf 102816082665643)) (node (lf 963883583311200390) (lf 7600923341861002149928) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1892455) (lf 860285396771553322) (lf 1892455) (lf 1892455))) (node (node (lf 10537246859) (lf 3326247) (lf 801731996492808228) (lf 10537246859)) (node (lf 62126769446959) (lf 954870335869190202) (lf 846774591849726002) (lf 62126769446959)) (node (lf 102158438002440724053245970) (lf 7084369475098456277038) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177963) (lf 945863686705791044) (lf 16175177963) (lf 16175177963))) (node (node (lf 12282159239) (lf 3162451) (lf 990895278289027108) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 1134999473395925016) (lf 9003074058645175894072) (lf 9076653868811560468630)) (node (lf 48934106587207) (lf 9150566950839874437184) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121131093) (lf 6789068428839538032652) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269903) (lf 3539321) (lf 8560172046994641551398) (lf 1269903)) (node (lf 68723839311917) (lf 7600833263271384809500) (lf 1062960569982255178) (lf 68723839311917)) (node (lf 14832853205) (lf 860278798225293332) (lf 14832853205) (lf 14832853205)) (node (lf 8389615707) (lf 8560181039900245147660) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409392645) (lf 2105593) (lf 8707691946493453205524) (lf 1409392645)) (node (lf 33538124898341) (lf 878307491996762156) (lf 1062950674377408560) (lf 33538124898341)) (node (lf 1663051) (lf 9150666016837537234984) (lf 1663051) (lf 1663051)) (node (lf 8121032807) (lf 105015977410608) (lf 8121032807) (lf 8121032807))) (node (node (lf 1171595) (lf 3326259) (lf 909820588183601188) (lf 1171595)) (node (lf 133602945163411) (lf 1116998271643877440) (lf 1062947375842721842) (lf 133602945163411)) (node (lf 1744981) (lf 9150566940944269787182) (lf 1744981) (lf 1744981)) (node (lf 16175194347) (lf 1044943972181205062) (lf 16175194347) (lf 16175194347))) (node (node (lf 6107389979) (lf 3440987) (lf 1044943972181000228) (lf 6107389979)) (node (lf 8120639513) (lf 981880382318559256) (lf 7969939299124273365052) (lf 8120639513)) (node (lf 1108003719927611542) (lf 9298276019115222040654) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147507) (lf 972854491231846412) (lf 8121147507) (lf 8121147507))) (node (node (lf 3020234789) (lf 107212852920344) (lf 891806189405732906) (lf 3020234789)) (node (lf 1135012671898730668) (lf 7896026204447548293148) (lf 1062970465587003472) (lf 1135012671898730668)) (node (lf 778327) (lf 990873288258060308) (lf 778327) (lf 778327)) (node (lf 68727732019261) (lf 8707908114877520871436) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1237127) (lf 3244301) (lf 7969876226739257507860) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 1135014320024813612) (lf 108857020432432) (lf 90673421238059478307651620)) (node (lf 14832722061) (lf 9150404810258172526636) (lf 14832722061) (lf 14832722061)) (node (lf 9150666052579048063144) (lf 860288695843356722) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10134659219) (lf 3375425) (lf 118753161773092) (lf 10134659219)) (node (lf 7852154901) (lf 1080981571400237142) (lf 8560172056890246201400) (lf 7852154901)) (node (lf 64327403610133) (lf 8855392018564662329398) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129454063665) (lf 118760074313808) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 51131384569877) (lf 3178857) (lf 1098993765584617508) (lf 51131384569877)) (node (lf 33539064487979) (lf 963875879145439256) (lf 1044942872669454404) (lf 33539064487979)) (node (lf 16711885013) (lf 107764958093380) (lf 16711885013) (lf 16711885013)) (node (lf 66528440393833) (lf 828739301008605196) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100616656707719) (lf 117660831105048) (lf 7969822195638356869162) (lf 100616656707719)) (node (lf 70922862534705) (lf 9150539909450900865052) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925349) (lf 107764957872164) (lf 1925349) (lf 1925349)) (node (lf 139105067180253) (lf 1062930883167944724) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 9597722763) (lf 3522845) (lf 972858889278717972) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 1135014320159031342) (lf 1098993765584617520) (lf 91277957943850287122169870)) (node (lf 61028197556295) (lf 9298086849239174463532) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846250187) (lf 972882535221231672) (lf 16846250187) (lf 16846250187))) (node (node (lf 83418980732527781374738436) (lf 3424585) (lf 882806686598234148) (lf 83418980732527781374738436)) (node (lf 30239992635415) (lf 819740897712504856) (lf 972878680488017976) (lf 30239992635415)) (node (lf 121510599237829) (lf 9298276008120105762874) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852679219) (lf 1062968266563772504) (lf 7852679219) (lf 7852679219))) (node (node (lf 846763051944411276) (lf 3482023) (lf 1044926379994775590) (lf 846763051944411276)) (node (lf 9224227823600260169882) (lf 1080981565829988376) (lf 945864778902536262) (lf 9224227823600260169882)) (node (lf 1126020867820175514) (lf 882810539720867852) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 141303956283609) (lf 8707691942095406694412) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 57727649128485) (lf 878301993364799516) (lf 891806190077001770) (lf 57727649128485)) (node (lf 1614019) (lf 8855211866882985787432) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 127550328922148) (lf 7852597349) (lf 7852597349)) (node (lf 9445872510601273245884) (lf 8707628896098669903892) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 1597573) (lf 1153058960071049406) (lf 7969795161945964691476) (lf 1597573)) (node (lf 129205167055019) (lf 864783498371137576) (lf 1044932977064558640) (lf 129205167055019)) (node (lf 5973270597) (lf 8855301938875533361192) (lf 5973270597) (lf 5973270597)) (node (lf 6912794663) (lf 882798991828877354) (lf 6912794663) (lf 6912794663))) (node (node (lf 11610988683) (lf 3375405) (lf 891803990382395428) (lf 11610988683)) (node (lf 62126769446953) (lf 1116994973108994106) (lf 882803388868755506) (lf 62126769446953)) (node (lf 133605092925651) (lf 9297978763947629002798) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175177957) (lf 1044942878508122180) (lf 16175177957) (lf 16175177957))) (node (node (lf 48932092846101) (lf 3342675) (lf 891820483057057828) (lf 48932092846101)) (node (lf 3825655833) (lf 864785690750451736) (lf 8560172059089269456956) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 9298276011418640646208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641320661) (lf 666609716033650700) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1564815) (lf 3391869) (lf 945847186716491814) (lf 1564815)) (node (lf 8389107741) (lf 8855211860285916020764) (lf 9002956974950468698186) (lf 8389107741)) (node (lf 139103053766813) (lf 860288693830090772) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 7969903243938975268876) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630683653) (lf 2105537) (lf 7453331363877431509012) (lf 4630683653)) (node (lf 59927477723179) (lf 954870334929666092) (lf 103359462211632) (lf 59927477723179)) (node (lf 12175328519691862294538) (lf 6862972516317008347180) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528037642281) (lf 108864469516336) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745222795) (lf 3359031) (lf 990885382684229668) (lf 11745222795)) (node (lf 1089971177395601554) (lf 954876383787122766) (lf 8707908135768241799218) (lf 1089971177395601554)) (node (lf 48933972369429) (lf 9298276001523035996206) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040943823) (lf 1098987168514957382) (lf 16040943823) (lf 16040943823))) (node (node (lf 14698127515) (lf 3178845) (lf 972888576092618788) (lf 14698127515)) (node (lf 66524279021593) (lf 864791188308672536) (lf 8707908141265799938108) (lf 66524279021593)) (node (lf 48934106603545) (lf 9298140914424935563348) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986667575) (lf 8560036924712169029644) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368103) (lf 107213926793240) (lf 1044928579018031146) (lf 1368103)) (node (lf 1135012671898615964) (lf 8855274910680699322396) (lf 1099008059235991632) (lf 1135012671898615964)) (node (lf 1802456) (lf 1062930883168428052) (lf 1802456) (lf 1802456)) (node (lf 68727329366077) (lf 81367081975828) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355835527) (lf 3211535) (lf 891794095449096212) (lf 13355835527)) (node (lf 130304812884109) (lf 864786796906020910) (lf 1098987168514752560) (lf 130304812884109)) (node (lf 15906414733) (lf 9297996777246626889772) (lf 15906414733) (lf 15906414733)) (node (lf 1117024664621449384) (lf 891817741525762098) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 12013723795) (lf 3506497) (lf 134148203610148) (lf 12013723795)) (node (lf 3825508373) (lf 1080983764853276739) (lf 891813886658396216) (lf 3825508373)) (node (lf 64327135043605) (lf 9298122883533751631926) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 134153237332048) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663781805736280076) (lf 3342697) (lf 1098997064119549988) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 1135012667535654936) (lf 8117513256112264724548) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 134153237332063) (lf 50033349713947) (lf 50033349713947)) (node (lf 66527500640313) (lf 972854491231944716) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8486322024707362447522) (lf 136352529055768) (lf 7231970447087142141994) (lf 8486322024707362447522)) (node (lf 96718788228421268288176160) (lf 9150566931048665137180) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925351) (lf 108858027065380) (lf 1925351) (lf 1925351)) (node (lf 141304224719037) (lf 6789149498030877360148) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11476787339) (lf 3490079) (lf 1098959680724140052) (lf 11476787339)) (node (lf 131403384971431) (lf 954870335600754742) (lf 1044956066809086000) (lf 131403384971431)) (node (lf 113813078204559) (lf 9150539918246993887276) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 882810542942093372) (lf 1941613) (lf 1941613))) (node (node (lf 954848892909928580) (lf 3195211) (lf 945857082320945188) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 963856087935844376) (lf 1098979471933440056) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 8855365002464456196160) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 1044956066809110620) (lf 16443662547) (lf 16443662547))) (node (node (lf 990895282651824268) (lf 3195253) (lf 9002812839971183280166) (lf 990895282651824268)) (node (lf 35738222026781) (lf 1117024657037197336) (lf 1062958370958999622) (lf 35738222026781)) (node (lf 51133398294557) (lf 945832893937762316) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905641107641) (lf 846753701128798220) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10920940896786848227364) (lf 878307490923020316) (lf 7969903260431649685546) (lf 10920940896786848227364)) (node (lf 1613893) (lf 6862972514117985091624) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 134148203995172) (lf 7315693637) (lf 7315693637)) (node (lf 1007735) (lf 846758097833033748) (lf 1007735) (lf 1007735)))))) (node (node (node (node (node (lf 286725) (lf 115457138689183988937637950) (lf 945837291111579668) (lf 286725)) (node (lf 127555698237606) (lf 981874339434151964) (lf 1044928579018293290) (lf 127555698237606)) (node (lf 1630279) (lf 9150368779262130241576) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 882796792805621798) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3260709) (lf 8560262109091584475156) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 1116999922186387510) (lf 1099008059235991600) (lf 1071961176664260750)) (node (lf 1071970524325265550) (lf 9298122878036193493036) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13429788193594314408036) (lf 1062954528037240892) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1237015) (lf 3359055) (lf 1098979471933243428) (lf 1237015)) (node (lf 135802102669479) (lf 774711497837576216) (lf 8560262128882793775160) (lf 135802102669479)) (node (lf 134704470204565) (lf 8855392024062220468288) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 1062977062656868447) (lf 16846315699) (lf 16846315699))) (node (node (lf 221207) (lf 3252619) (lf 7969822193439333613606) (lf 221207)) (node (lf 33539064438813) (lf 7600815248872875294748) (lf 8560262136579375169606) (lf 33539064438813)) (node (lf 1567320846287716380) (lf 1044912086343999500) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445854497302812360920) (lf 7305793435686459179020) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1204363) (lf 8658034753) (lf 7305739396888977145876) (lf 1204363)) (node (lf 8633913990596238000266) (lf 783720904101576748) (lf 891813885987192880) (lf 8633913990596238000266)) (node (lf 5973352517) (lf 9298086847040151207976) (lf 5973352517) (lf 5973352517)) (node (lf 16040911047) (lf 1044928579018416170) (lf 16040911047) (lf 16040911047))) (node (node (lf 1417357) (lf 3440943) (lf 1044926379994693668) (lf 1417357)) (node (lf 1466419) (lf 927848738507571264) (lf 8707755013380910923826) (lf 1466419)) (node (lf 120410953375891) (lf 9150449847353957941294) (lf 120410953375891) (lf 120410953375891)) (node (lf 15906676909) (lf 1098986069003329604) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330573028833030774806) (lf 3424599) (lf 1062957271447273508) (lf 10330573028833030774806)) (node (lf 31339772715033) (lf 1080958476085461016) (lf 7969903270327254335548) (lf 31339772715033)) (node (lf 135804250415303) (lf 8043744299713359953998) (lf 135804250415303) (lf 135804250415303)) (node (lf 9298276040563618513108) (lf 76969035464716) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 303139) (lf 3539325) (lf 9002956955159259398182) (lf 303139)) (node (lf 103916399599773) (lf 7822203199355556839452) (lf 990907372917112912) (lf 103916399599773)) (node (lf 1810589) (lf 909808494965243924) (lf 1810589) (lf 1810589)) (node (lf 16846250203) (lf 1044912086343876620) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 8560136008302017871892) (lf 10000375941)) (node (lf 33538393350157) (lf 1080958476085461027) (lf 891820483057057840) (lf 33538393350157)) (node (lf 15772377291) (lf 8855220876281263800364) (lf 15772377291) (lf 15772377291)) (node (lf 132506789404841) (lf 118760074313776) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171597) (lf 3522871) (lf 101158828245028) (lf 1171597)) (node (lf 3825623061) (lf 1135020368882270286) (lf 8560136028093227171896) (lf 3825623061)) (node (lf 46734814781461) (lf 7822284278442500816950) (lf 46734814781461) (lf 46734814781461)) (node (lf 8855513644349823500462) (lf 990902975072010314) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14698373275) (lf 3342685) (lf 120952453726244) (lf 14698373275)) (node (lf 105565532897448) (lf 1116992771199516696) (lf 8560181070686570725444) (lf 105565532897448)) (node (lf 5973385241) (lf 9298140915524447191126) (lf 5973385241) (lf 5973385241)) (node (lf 16577880279) (lf 7231889365801174908940) (lf 16577880279) (lf 16577880279))) (node (node (lf 88858040197222780681601030) (lf 107214866432024) (lf 7453286339975785627690) (lf 88858040197222780681601030)) (node (lf 1581247) (lf 8855301932278463594524) (lf 9003074085033454960744) (lf 1581247)) (node (lf 876645) (lf 12818186276) (lf 876645) (lf 876645)) (node (lf 114852675792889672658288700) (lf 891794094777729044) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1384581) (lf 3473689) (lf 8707754996888236507156) (lf 1384581)) (node (lf 129754989961356) (lf 963865988708352046) (lf 118753162035248) (lf 129754989961356)) (node (lf 129757137682572) (lf 8855301941074556616748) (lf 129757137682572) (lf 129757137682572)) (node (lf 7181262891) (lf 1044932977064927282) (lf 7181262891) (lf 7181262891))) (node (node (lf 7748434236364146507923) (lf 3227973) (lf 97861903990820) (lf 7748434236364146507923)) (node (lf 7852236821) (lf 1135026965952036954) (lf 8707755016679445807160) (lf 7852236821)) (node (lf 119311307530389) (lf 7896071256936496496698) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753663541484) (lf 1062964968028889170) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 121506572230805) (lf 3309933) (lf 1099005860212703268) (lf 121506572230805)) (node (lf 138001394393259) (lf 1135020364117164056) (lf 9002983993249698086980) (lf 138001394393259)) (node (lf 138003542139091) (lf 860278797688422412) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445145505848) (lf 801717704855011340) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 26940786663461) (lf 774704900767768604) (lf 8117414162626811232298) (lf 26940786663461)) (node (lf 140750441922748) (lf 6715389554328785485864) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 115461539381284) (lf 1925315) (lf 1925315)) (node (lf 139104664395965) (lf 9002758786880050085908) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 155659) (lf 2105535) (lf 1062930883168043028) (lf 155659)) (node (lf 90068884532267570048622626) (lf 1116999920441557020) (lf 8707836073776157229098) (lf 90068884532267570048622626)) (node (lf 98531217821735768159698950) (lf 7822239234749645635624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 1098983323579875366) (lf 15906676933) (lf 15906676933))) (node (node (lf 1206988891270258698) (lf 3211559) (lf 9003056024455457079316) (lf 1206988891270258698)) (node (lf 62125695688749) (lf 878307492936286266) (lf 8560118010396182773810) (lf 62125695688749)) (node (lf 50033618231379) (lf 9150666019036560490540) (lf 50033618231379) (lf 50033618231379)) (node (lf 13429788191944845590572) (lf 909834889686761540) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5838921751) (lf 3211601) (lf 103359462211620) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 954855485616750616) (lf 9003002001051137835064) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 8855401031261475225664) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389566579) (lf 1099008059235991647) (lf 8389566579) (lf 8389566579))) (node (node (lf 778263) (lf 3449251) (lf 8707709970787567370278) (lf 778263)) (node (lf 4362575901) (lf 6420241642551826022428) (lf 9003074066341757288518) (lf 4362575901)) (node (lf 1810651) (lf 1098955282677751820) (lf 1810651) (lf 1810651)) (node (lf 2056315) (lf 8707745985290935238668) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597587) (lf 2105597) (lf 7969822183543728963604) (lf 1597587)) (node (lf 33538393350187) (lf 837764099630121004) (lf 972878680487821360) (lf 33538393350187)) (node (lf 1477229061658427460) (lf 9298113868637915480104) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 15503777959) (lf 105015306240048) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154239499) (lf 3211569) (lf 846770192460890148) (lf 3154239499)) (node (lf 92487031319406406267060242) (lf 981891934036115520) (lf 972875381953134642) (lf 92487031319406406267060242)) (node (lf 8929188018558074372242) (lf 9150539919346505515054) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211023) (lf 945864779774967878) (lf 7584211023) (lf 7584211023))) (node (node (lf 3959660571) (lf 3211609) (lf 945864778902454308) (lf 3959660571)) (node (lf 8120705081) (lf 864786790262095896) (lf 1044938474622943292) (lf 8120705081)) (node (lf 972895731106496662) (lf 9298140911126400680014) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1135041812513980628) (lf 891789696731217932) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1368227) (lf 3441023) (lf 828755793683021866) (lf 1368227)) (node (lf 139101174472861) (lf 9297942725255005323292) (lf 1062968266563715152) (lf 139101174472861)) (node (lf 139103053717661) (lf 972882532805312532) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 8117540246923703418892) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 7453367392674450538516) (lf 2617434119)) (node (lf 59927477723173) (lf 1116987276527599660) (lf 1044942872669356080) (lf 59927477723173)) (node (lf 15906463941) (lf 7822239236948668891180) (lf 15906463941) (lf 15906463941)) (node (lf 136904835899561) (lf 129749620613168) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5570207763) (lf 3473723) (lf 111055640854564) (lf 5570207763)) (node (lf 7852236851) (lf 1117009268907638868) (lf 882806687403638840) (lf 7852236851)) (node (lf 51133264076821) (lf 9150449851752004452406) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129722695729) (lf 1062960569982378058) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 51129505521677) (lf 3228003) (lf 972892974139195428) (lf 51129505521677)) (node (lf 1116998273120780456) (lf 1080966172666970136) (lf 9002920942854914785348) (lf 1116998273120780456)) (node (lf 14564384981) (lf 9298276037806919712880) (lf 14564384981) (lf 14564384981)) (node (lf 16577650871) (lf 7969759128750899150860) (lf 16577650871) (lf 16577650871))) (node (node (lf 100617059377319) (lf 116559171977240) (lf 6936804527508742930474) (lf 100617059377319)) (node (lf 1581121) (lf 8043708243428550230044) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 103358321360932) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 972858889278357524) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2885787659) (lf 3391773) (lf 7969903248337021779988) (lf 2885787659)) (node (lf 26941189316623) (lf 1116988376039227438) (lf 134148203872304) (lf 26941189316623)) (node (lf 44535523139655) (lf 7896134299634698403884) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906726059) (lf 882810542673657912) (lf 15906726059) (lf 15906726059))) (node (node (lf 46731190542357) (lf 3162439) (lf 1062947375842476068) (lf 46731190542357)) (node (lf 11363716799950965997588) (lf 1135043458626453624) (lf 8560199078488010473528) (lf 11363716799950965997588)) (node (lf 134704470319301) (lf 8043735281518988918842) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986913395) (lf 990910671653404760) (lf 7986913395) (lf 7986913395))) (node (node (lf 121506572181645) (lf 3408241) (lf 846767993437683750) (lf 121506572181645)) (node (lf 9224227824150620029098) (lf 1117009263874179096) (lf 9003074065242245660740) (lf 9224227824150620029098)) (node (lf 1126020867820241098) (lf 860285394758287372) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 136905775456473) (lf 828739302619283468) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 57727649128487) (lf 783715955829489692) (lf 7453367404769078444074) (lf 57727649128487)) (node (lf 581699) (lf 7822194198753371848744) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 120959097602084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345000124) (lf 7231889370199221420052) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1138821) (lf 2023663) (lf 7231925398996240449556) (lf 1138821)) (node (lf 102815948431499) (lf 878296496611885096) (lf 828760191729549360) (lf 102815948431499)) (node (lf 1035941177349128326) (lf 7822284270745919422504) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 860288695306485802) (lf 7047274567) (lf 7047274567))) (node (node (lf 11610988683) (lf 3424553) (lf 828753594659684388) (lf 11610988683)) (node (lf 35737416605737) (lf 981886984287633466) (lf 8117414167024857743410) (lf 35737416605737)) (node (lf 102158438020455122562727954) (lf 7822239238048180518958) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980484331) (lf 945863680263340100) (lf 16980484331) (lf 16980484331))) (node (node (lf 14429642887) (lf 3195219) (lf 1044938474622779428) (lf 14429642887)) (node (lf 1515577) (lf 783720896249823256) (lf 7305793462074738245692) (lf 1515577)) (node (lf 65426915254355) (lf 9298140903429819285568) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389566549) (lf 6936642381429482881036) (lf 8389566549) (lf 8389566549))) (node (node (lf 1564827) (lf 3187075) (lf 9002893904764476096550) (lf 1564827)) (node (lf 68723839311901) (lf 7822194192156302082076) (lf 1098989367538090058) (lf 68723839311901)) (node (lf 121510733455517) (lf 860280997248581652) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389615675) (lf 8707754992490189996044) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 17249018049) (lf 9002839851673342902292) (lf 2483134469)) (node (lf 24741897609229) (lf 927836092177694764) (lf 1098979471933243440) (lf 24741897609229)) (node (lf 12175328519692063694914) (lf 9298239969427482083368) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584161893) (lf 103360468844592) (lf 7584161893) (lf 7584161893))) (node (node (lf 1171591) (lf 3375413) (lf 93463857414180) (lf 1171591)) (node (lf 133603213598867) (lf 1116999922857476160) (lf 1098976173398556722) (lf 133603213598867)) (node (lf 51133264076883) (lf 9298140893534214635566) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194343) (lf 1062958376529264710) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537361555) (lf 3473755) (lf 1062958370958917668) (lf 10537361555)) (node (lf 35737953443865) (lf 1080959575597105176) (lf 8117540273311982485564) (lf 35737953443865)) (node (lf 1777753) (lf 8043744303011894837332) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 1044912086343516172) (lf 8121147495) (lf 8121147495))) (node (node (lf 3020201989) (lf 92369915805720) (lf 909820588183650346) (lf 3020201989)) (node (lf 1135012671898730652) (lf 8855256896282189807644) (lf 1098999263142838352) (lf 1135012671898730652)) (node (lf 778319) (lf 1044940126843371540) (lf 778319) (lf 778319)) (node (lf 70926889558125) (lf 9003074034455920082956) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1368199) (lf 3260685) (lf 8117450179329202356244) (lf 1368199)) (node (lf 103915460059277) (lf 819750800632234030) (lf 972886377069330480) (lf 103915460059277)) (node (lf 15906463885) (lf 9297978762848117375020) (lf 15906463885) (lf 15906463885)) (node (lf 1080992019110461608) (lf 860290894866645042) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10403094675) (lf 3408193) (lf 120952453464100) (lf 10403094675)) (node (lf 4094107685) (lf 1117010368419266646) (lf 8707746009480191049784) (lf 4094107685)) (node (lf 64327672045637) (lf 9150539923744552026166) (lf 64327672045637) (lf 64327672045637)) (node (lf 111225898279995991999184944) (lf 120959097602128) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 51131384569869) (lf 3211625) (lf 990910671452045348) (lf 51131384569869)) (node (lf 32439015923739) (lf 981890277923356696) (lf 1062957271447371844) (lf 32439015923739)) (node (lf 136354006221012) (lf 115461539487826) (lf 136354006221012) (lf 136354006221012)) (node (lf 66528306077785) (lf 846753699786522636) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 127005875314855) (lf 119859854393368) (lf 8560118005998136262698) (lf 127005875314855)) (node (lf 96716463925156082222497824) (lf 9298113862040845713436) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990885) (lf 107758515421220) (lf 1990885) (lf 1990885)) (node (lf 139105067180221) (lf 1098959680723779604) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 10403029131) (lf 3359007) (lf 990873288056635412) (lf 10403029131)) (node (lf 91277957943850287122137102) (lf 864791194952532022) (lf 990910671452045360) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 7896161321232462676012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250155) (lf 1044940129259290680) (lf 16846250155) (lf 16846250155))) (node (node (lf 117108525670547) (lf 3457353) (lf 891813885987192868) (lf 117108525670547)) (node (lf 65424633258023) (lf 837755296490422296) (lf 990893079265935416) (lf 65424633258023)) (node (lf 134705007239381) (lf 7822347334334842257472) (lf 134705007239381) (lf 134705007239381)) (node (lf 7718199347) (lf 1098997069152944216) (lf 7718199347) (lf 7718199347))) (node (node (lf 990878240020267148) (lf 3506545) (lf 1098969576328527910) (lf 990878240020267148)) (node (lf 1548349) (lf 1117010363385823256) (lf 972886377069412422) (lf 1548349)) (node (lf 1126020317460381850) (lf 882782499154460684) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956283577) (lf 9002839847275296391180) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 57728185999397) (lf 837759151358033948) (lf 8707755008982864412714) (lf 57728185999397)) (node (lf 1630403) (lf 9150359772062875484200) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 129755190755364) (lf 7047258181) (lf 7047258181)) (node (lf 1056891) (lf 9002776801278559600660) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1138823) (lf 8658067577) (lf 8560090972305744085012) (lf 1138823)) (node (lf 129205167022219) (lf 981877088682983464) (lf 1062947375842476080) (lf 129205167022219)) (node (lf 7047012421) (lf 9150449844055423057960) (lf 7047012421) (lf 7047012421)) (node (lf 16040927463) (lf 891817740988891178) (lf 16040927463) (lf 16040927463))) (node (node (lf 10537246853) (lf 3440941) (lf 91264834125860) (lf 10537246853)) (node (lf 11215908654132681343016) (lf 1116999922454822970) (lf 7969876243231931924530) (lf 11215908654132681343016)) (node (lf 118211795902611) (lf 8855274920576303972398) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980517101) (lf 1044942872669577284) (lf 16980517101) (lf 16980517101))) (node (node (lf 10330428900450345598996) (lf 3391829) (lf 107757508788260) (lf 10330428900450345598996)) (node (lf 8120639543) (lf 927836086473162776) (lf 8707746011679214305340) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 8043735292514105196622) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028069) (lf 8707529812508821061644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 104463940632718) (lf 3416479) (lf 972868784883367974) (lf 104463940632718)) (node (lf 68723570745373) (lf 9150359765465805717532) (lf 9002983996548232970314) (lf 68723570745373)) (node (lf 1810645) (lf 860290892853379092) (lf 1810645) (lf 1810645)) (node (lf 16980599003) (lf 9002920912068589207564) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630814725) (lf 3162371) (lf 846758099175309332) (lf 4630814725)) (node (lf 59926403964941) (lf 963864889196724268) (lf 990895278289027120) (lf 59926403964941)) (node (lf 99740291233317385788735498) (lf 7084333445201925619756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161833) (lf 111063492804656) (lf 7584161833) (lf 7584161833))) (node (node (lf 13892706443) (lf 3408183) (lf 1044928579017981988) (lf 13892706443)) (node (lf 1089973376418857106) (lf 963883583041880142) (lf 9003056040948131495986) (lf 1089973376418857106)) (node (lf 51132995625029) (lf 7896044233139708969014) (lf 51132995625029) (lf 51132995625029)) (node (lf 16040943791) (lf 111063492853834) (lf 16040943791) (lf 16040943791))) (node (node (lf 12550627475) (lf 3195229) (lf 1062960569982205988) (lf 12550627475)) (node (lf 106115288719529) (lf 927841584031383576) (lf 891820483728162884) (lf 106115288719529)) (node (lf 8120901719) (lf 9150666041026793046100) (lf 8120901719) (lf 8120901719)) (node (lf 16712130803) (lf 8707610877302113878028) (lf 16712130803) (lf 16712130803))) (node (node (lf 30239724216359) (lf 95668450738200) (lf 1062942977795948586) (lf 30239724216359)) (node (lf 532543) (lf 9150422815860589019164) (lf 9002984000946279481426) (lf 532543)) (node (lf 17181671640) (lf 1098983322371915796) (lf 17181671640) (lf 17181671640)) (node (lf 68727329235005) (lf 801722100888141844) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11208417415) (lf 3293461) (lf 7748524305053594992660) (lf 11208417415)) (node (lf 103365704237196) (lf 878307492130979886) (lf 972888576092618800) (lf 103365704237196)) (node (lf 15906611341) (lf 7600923344060025405484) (lf 15906611341) (lf 15906611341)) (node (lf 1925227) (lf 105015306485810) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3522881) (lf 828760191729549348) (lf 14161207443)) (node (lf 7852204069) (lf 1080983770423492698) (lf 7748524324844804292664) (lf 7852204069)) (node (lf 102762974726248130400632852) (lf 8855419040162426601526) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 972892981051457618) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 85837127663780156267462668) (lf 3178861) (lf 1044956066809085988) (lf 85837127663780156267462668)) (node (lf 103916399648939) (lf 954876376337989656) (lf 8560235113882099269700) (lf 103916399648939)) (node (lf 104576584825608357357961290) (lf 860268902083624972) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 113643749955258445950943320) (lf 990868890009862156) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 8486285992611741450374) (lf 138549404860440) (lf 7305757423382114566186) (lf 8486285992611741450374)) (node (lf 96718788228421268019740704) (lf 9150666010240467468316) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990887) (lf 111063492804644) (lf 1990887) (lf 1990887)) (node (lf 141304224653533) (lf 6936723450620822208532) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13624270987) (lf 3522847) (lf 7969939277134040809492) (lf 13624270987)) (node (lf 131403384971407) (lf 963877534855512118) (lf 1062970465587003440) (lf 131403384971407)) (node (lf 130855776895174) (lf 9298113870836938735660) (lf 130855776895174) (lf 130855776895174)) (node (lf 68727060930667) (lf 882808887433527356) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 116558702747794) (lf 3244363) (lf 972878680487821348) (lf 116558702747794)) (node (lf 93696104730989123407757334) (lf 981870486713761816) (lf 7969939296925250109496) (lf 93696104730989123407757334)) (node (lf 134704738771093) (lf 9150512907644345892928) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 1062970471157170268) (lf 16443662515) (lf 16443662515))) (node (node (lf 270363) (lf 3228021) (lf 6936804525309719674918) (lf 270363)) (node (lf 68723839311931) (lf 1135039055815114776) (lf 1098987168514834502) (lf 68723839311931)) (node (lf 68725718605853) (lf 972882532268441612) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185305) (lf 7969840193544191967244) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12416524455) (lf 927831143905607708) (lf 8560199070791429079082) (lf 12416524455)) (node (lf 11953940565910645915652) (lf 7084333443002902364200) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 860280998456541222) (lf 7315693605) (lf 7315693605)) (node (lf 1007711) (lf 882786895388868628) (lf 1007711) (lf 1007711)))))) (node (node (node (node (node (lf 548869) (lf 2105595) (lf 972858889278455828) (lf 548869)) (node (lf 1400875) (lf 981891931620196380) (lf 1062942977796210730) (lf 1400875)) (node (lf 5839118407) (lf 9297942731852075089960) (lf 5839118407) (lf 5839118407)) (node (lf 16443580645) (lf 909832139229970470) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3309861) (lf 9002983966861419020308) (lf 1155085)) (node (lf 1071961176664227982) (lf 1135007172595253302) (lf 6936804531906789441586) (lf 1071961176664227982)) (node (lf 7583965263) (lf 8855419034664868462636) (lf 7583965263) (lf 7583965263)) (node (lf 110016824881924623630630956) (lf 1098983325056270396) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1677910035) (lf 3440975) (lf 882808885621522468) (lf 1677910035)) (node (lf 135802102669463) (lf 783718697226534936) (lf 8707836081472738623544) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 9150539929242110165056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16309182643) (lf 1099005865245966440) (lf 16309182643) (lf 16309182643))) (node (node (lf 221199) (lf 3375481) (lf 8560118003799113007142) (lf 221199)) (node (lf 68723570860077) (lf 7822176177757792567324) (lf 9003002008747719229510) (lf 68723570860077)) (node (lf 12839492372788973043740) (lf 1062954524816015372) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445854497302812360888) (lf 882782498147827724) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1335435) (lf 8657969217) (lf 7453313349478921994260) (lf 1335435)) (node (lf 8633913991695749628042) (lf 878297596391964716) (lf 909828284765110320) (lf 8633913991695749628042)) (node (lf 7047094341) (lf 8043735271623384268840) (lf 7047094341) (lf 7047094341)) (node (lf 16040911015) (lf 1062954526829281322) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537246853) (lf 3457327) (lf 1062940778772611108) (lf 10537246853)) (node (lf 3959873587) (lf 954870336271843392) (lf 9002902918560800620594) (lf 3959873587)) (node (lf 133605092909203) (lf 9298023799943902789678) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980484269) (lf 909835989198389318) (lf 16980484269) (lf 16980484269))) (node (node (lf 10330573028833030774804) (lf 3473751) (lf 1098986069003108388) (lf 10330573028833030774804)) (node (lf 66524279136281) (lf 1116987273641295896) (lf 8707773033276978577468) (lf 66524279136281)) (node (lf 119311441649815) (lf 9150548944137946316878) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135043461982863588) (lf 828739301008506892) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 319523) (lf 3359103) (lf 8560262118987189125158) (lf 319523)) (node (lf 139100906021037) (lf 8043564128240474112028) (lf 1098993765584617552) (lf 139100906021037)) (node (lf 16980353181) (lf 105013293219860) (lf 16980353181) (lf 16980353181)) (node (lf 16846250171) (lf 1062926485121794060) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221601413) (lf 3293443) (lf 8707709960891962720276) (lf 13221601413)) (node (lf 59927477755949) (lf 1080958479508570156) (lf 107757508788272) (lf 59927477755949)) (node (lf 120410416439435) (lf 9150368781461153497132) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835915945) (lf 120952655151152) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1163404) (lf 3359035) (lf 103358119936036) (lf 1163404)) (node (lf 7852204083) (lf 963886881576763476) (lf 8707709980683172020280) (lf 7852204083)) (node (lf 64327135158293) (lf 7896071254737473241142) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 1044946177043005514) (lf 1974385) (lf 1974385))) (node (node (lf 8043618171440365453450) (lf 3318163) (lf 127550328799268) (lf 8043618171440365453450)) (node (lf 1116998273120780456) (lf 864793387331960856) (lf 9002902928456405270596) (lf 1116998273120780456)) (node (lf 66526426865689) (lf 9150666044325327929434) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577880247) (lf 7305676342096147333132) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811120685952419553314) (lf 105564055535640) (lf 7748434245155675324458) (lf 88859811120685952419553314)) (node (lf 1564859) (lf 9150449837458353291292) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 105015306240036) (lf 942181) (lf 942181)) (node (lf 114852675792889672121417788) (lf 909808493555646484) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11275387012) (lf 3490073) (lf 9002902902068126203924) (lf 11275387012)) (node (lf 1433647) (lf 963877534318641198) (lf 120952453726256) (lf 1433647)) (node (lf 1062970471896088716) (lf 9150449846254446313516) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040960235) (lf 1062954527366152242) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3260741) (lf 945853783786012708) (lf 1220629)) (node (lf 7852040213) (lf 1117024662070427760) (lf 9002902921859335503928) (lf 7852040213)) (node (lf 121510330785989) (lf 8855301948771138011194) (lf 121510330785989) (lf 121510330785989)) (node (lf 140753663541480) (lf 1098993770618060882) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 103914386186381) (lf 3342701) (lf 1099008059235991588) (lf 103914386186381)) (node (lf 102816351084699) (lf 963886874261880856) (lf 9003002007648207601732) (lf 102816351084699)) (node (lf 121510733439131) (lf 860280996711710732) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955257345633878072) (lf 9002812825677532119052) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 31338833174565) (lf 774708756574732316) (lf 8560136020396645777450) (lf 31338833174565)) (node (lf 140750441922744) (lf 6862963506918730334248) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 115455096930340) (lf 1925283) (lf 1925283)) (node (lf 139104127525053) (lf 765693303735009300) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 286739) (lf 2056439) (lf 1098959680723877908) (lf 286739)) (node (lf 90068884478223274941366282) (lf 1134996726765027356) (lf 9002983978956046925866) (lf 90068884478223274941366282)) (node (lf 127008023109831) (lf 8855256902879259574312) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547845) (lf 1098969576328912934) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887652997285959254020) (lf 3227943) (lf 9003074038853966594068) (lf 9887652997285959254020)) (node (lf 35737416622121) (lf 927843788759089210) (lf 8707691962986127622194) (lf 35737416622121)) (node (lf 102158438020456222141603906) (lf 9298239971626505338924) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13429788193594314358828) (lf 909834883244310596) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 12282159251) (lf 3260753) (lf 945859281344233508) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1080956277062172696) (lf 8707908139066776682552) (lf 9076653869361651925142)) (node (lf 9003002018649834291348) (lf 9298122889031309770816) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727597867093) (lf 666609713080860684) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572614215221262) (lf 3473785) (lf 9002857875967457067046) (lf 86441664369572614215221262)) (node (lf 8389140541) (lf 6715389547731715719196) (lf 972888576092667978) (lf 8389140541)) (node (lf 16980353243) (lf 105013292859412) (lf 16980353243) (lf 16980353243)) (node (lf 8389615731) (lf 891789697402585100) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 7158066364012550996100) (lf 17249050817) (lf 8117396136133673811988) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 878304193461829676) (lf 990893079265738800) (lf 26941055131661)) (node (lf 1477237858288402502) (lf 8855419032465845207080) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 9076870068535266164902) (lf 105015708942384) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301985295) (lf 3244337) (lf 882798990016725028) (lf 5301985295)) (node (lf 102816619585683) (lf 1080969474624847936) (lf 990889780731052082) (lf 102816619585683)) (node (lf 8929206032956583854226) (lf 9298113871936450363438) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584210991) (lf 972886377539240006) (lf 7584210991) (lf 7584210991))) (node (node (lf 6107144219) (lf 3359067) (lf 972886377069330468) (lf 6107144219)) (node (lf 3825541145) (lf 954858784151683096) (lf 1062952873400860732) (lf 3825541145)) (node (lf 1108004270019068054) (lf 9150666037728258162766) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1135043461982748884) (lf 909804095509135372) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1400995) (lf 3506559) (lf 846770192460939306) (lf 1400995)) (node (lf 139100905906333) (lf 7084369465202851627036) (lf 1098997064119550032) (lf 139100905906333)) (node (lf 16980353181) (lf 972858889748545556) (lf 16980353181) (lf 16980353181)) (node (lf 68727732084845) (lf 8707836057283482812428) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 882786896194338836) (lf 4765048839)) (node (lf 59926403915789) (lf 1116999921515298860) (lf 1062957271447273520) (lf 59926403915789)) (node (lf 13624713357) (lf 7896026213243641315372) (lf 13624713357) (lf 13624713357)) (node (lf 136905372803241) (lf 134153237332016) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5570256915) (lf 3506491) (lf 5369102372) (lf 5570256915)) (node (lf 3422855189) (lf 1135023667417153620) (lf 7748515317645549535288) (lf 3422855189)) (node (lf 64327403610181) (lf 9298023804341949300790) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722499121) (lf 1098989367538212938) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 33537050976269) (lf 3260771) (lf 990907372917112868) (lf 33537050976269)) (node (lf 136352328261800) (lf 927847081589604376) (lf 945863679390908484) (lf 136352328261800)) (node (lf 136903762043093) (lf 105013293342740) (lf 136903762043093) (lf 136903762043093)) (node (lf 9150697582724241866934) (lf 8560054939110678544396) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 96218610196615) (lf 116561319460888) (lf 7305739408983605051434) (lf 96218610196615)) (node (lf 35738222010417) (lf 8855364982673246896156) (lf 35738222010417) (lf 35738222010417)) (node (lf 106994141370981130044981282) (lf 105015977410596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245789) (lf 990873288056274964) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 5033271307) (lf 3440925) (lf 9002920916466635718676) (lf 5033271307)) (node (lf 25841409253391) (lf 1116999921649516590) (lf 972892974139195440) (lf 25841409253391)) (node (lf 61028331806795) (lf 8855364991469339918380) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943819) (lf 891817741928415288) (lf 16040943819) (lf 16040943819))) (node (node (lf 5704458261) (lf 3342663) (lf 1098976173398310948) (lf 5704458261)) (node (lf 1499191) (lf 774704900767711256) (lf 9002920936257845018680) (lf 1499191)) (node (lf 117112149942421) (lf 8043744288718243676218) (lf 117112149942421) (lf 117112149942421)) (node (lf 8255348851) (lf 1044953867785855064) (lf 8255348851) (lf 8255348851))) (node (node (lf 121508719730837) (lf 3441009) (lf 91264834207782) (lf 121508719730837)) (node (lf 9224227824150620029082) (lf 1135023662652096536) (lf 7748542346939895201862) (lf 9224227824150620029082)) (node (lf 990912328639266970) (lf 860288693293219852) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 136905775456441) (lf 7969822179145682452492) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 57728185999399) (lf 878297595318222876) (lf 882798990822244394) (lf 57728185999399)) (node (lf 614467) (lf 7895981175048344272936) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 120952655151140) (lf 1876069) (lf 1876069)) (node (lf 9445872513899808129212) (lf 7453250299084138692628) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 1204357) (lf 2023615) (lf 7305712375291212873748) (lf 1204357)) (node (lf 129205167038635) (lf 783718705078321192) (lf 846774590507466800) (lf 129205167038635)) (node (lf 1035945575395639430) (lf 7896071247040891846696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 860290894329774122) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155211) (lf 3162411) (lf 846767993437601828) (lf 1155211)) (node (lf 62125695672361) (lf 981891933633462330) (lf 9002857882564526833714) (lf 62125695672361)) (node (lf 102158438020456222074355730) (lf 8855256906177794457646) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 15906726061) (lf 972885278027612228) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429905047) (lf 3227987) (lf 1062952873400696868) (lf 14429905047)) (node (lf 4362543159) (lf 819749693805658136) (lf 882808886426894396) (lf 4362543159)) (node (lf 48934106587159) (lf 9150666030031676768320) (lf 48934106587159) (lf 48934106587159)) (node (lf 112434676557187077582389332) (lf 7231790286609372577804) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1237135) (lf 3219847) (lf 8560181054193896308774) (lf 1237135)) (node (lf 4094009373) (lf 7895981168451274506268) (lf 7969939306820854759498) (lf 4094009373)) (node (lf 16980353243) (lf 105013292957716) (lf 16980353243) (lf 16980353243)) (node (lf 8255135803) (lf 9002902897670079692812) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630618117) (lf 2105585) (lf 7231970434992514236436) (lf 4630618117)) (node (lf 59926403964965) (lf 927848737165393964) (lf 882808885621522480) (lf 59926403964965)) (node (lf 12175256455500754599946) (lf 9298275998224501112872) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032805) (lf 107764957872176) (lf 8121032805) (lf 8121032805))) (node (node (lf 1433743) (lf 3391797) (lf 945849385739436068) (lf 1433743)) (node (lf 837769598262853778) (lf 1135012670153392192) (lf 8560262125584258891826) (lf 837769598262853778)) (node (lf 48933972369477) (lf 9150666020136072118318) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194319) (lf 1062958370959122502) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537361547) (lf 3490139) (lf 1098987168514752548) (lf 10537361547)) (node (lf 66524816023593) (lf 1116988373152940056) (lf 9002983988851651575868) (lf 66524816023593)) (node (lf 5973401685) (lf 9150548947436481200212) (lf 5973401685) (lf 5973401685)) (node (lf 8121147479) (lf 1062926485121433612) (lf 8121147479) (lf 8121147479))) (node (node (lf 6778363941) (lf 107213658325016) (lf 93463857463338) (lf 6778363941)) (node (lf 9298023808194401632412) (lf 9297978754052024352796) (lf 1062977062656868432) (lf 9298023808194401632412)) (node (lf 17248788697) (lf 1044916484390510612) (lf 17248788697) (lf 17248788697)) (node (lf 70926889558109) (lf 747678904554389524) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1630343) (lf 3293453) (lf 8560172037099036901396) (lf 1630343)) (node (lf 130304812884139) (lf 878301994572759086) (lf 1044943972181000240) (lf 130304812884139)) (node (lf 15906611397) (lf 7084387488397454164012) (lf 15906611397) (lf 15906611397)) (node (lf 1117020816129425576) (lf 882810542271004722) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12013707411) (lf 3440961) (lf 127550328537124) (lf 12013707411)) (node (lf 4094107669) (lf 1135024766928781398) (lf 9002893914660080746552) (lf 4094107669)) (node (lf 51132995510293) (lf 9298113876334496874550) (lf 51132995510293) (lf 51132995510293)) (node (lf 111225898279995991998988336) (lf 127556167467088) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 85835946946058649289785356) (lf 3228009) (lf 1044953867785797668) (lf 85835946946058649289785356)) (node (lf 94905178124558541550665770) (lf 1080969471201902616) (lf 1098986069003206724) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 118760074371160) (lf 1794139) (lf 1794139)) (node (lf 66528306077753) (lf 882782497342357516) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 100617059360903) (lf 131954482479128) (lf 8707691958588081111082) (lf 100617059360903)) (node (lf 96718788228421268288241712) (lf 8043744272225569259548) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876163) (lf 108856349286436) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 747678905225494548) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11476770955) (lf 3408159) (lf 1044916484390387732) (lf 11476770955)) (node (lf 91277957943849737030778894) (lf 878307492667850806) (lf 1044953867785797680) (lf 91277957943849737030778894)) (node (lf 100949364644900102929432590) (lf 8043735273822407524396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15772246187) (lf 1098983324787834936) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525670533) (lf 3539273) (lf 909828284765110308) (lf 117108525670533)) (node (lf 93694038668630720082395158) (lf 864776894657298456) (lf 1044936275599687736) (lf 93694038668630720082395158)) (node (lf 121510599237781) (lf 7896134310629814681664) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 1098997064119607384) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282651873428) (lf 3539313) (lf 6789203551122010554406) (lf 990895282651873428)) (node (lf 4362575931) (lf 1080983764853276696) (lf 990900775847329862) (lf 4362575931)) (node (lf 1810525) (lf 891789698409218060) (lf 1810525) (lf 1810525)) (node (lf 136905641238745) (lf 7231970430594467725324) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57728186064937) (lf 878304192388087836) (lf 9002902914162754109482) (lf 57728186064937)) (node (lf 1663171) (lf 9297933724652820332584) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 129749620613156) (lf 7047258149) (lf 7047258149)) (node (lf 1056887) (lf 801722100888240148) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1204359) (lf 8658067569) (lf 9002812830075578630164) (lf 1204359)) (node (lf 6862972516324592599178) (lf 1080956280485314600) (lf 1098976173398310960) (lf 6862972516324592599178)) (node (lf 5973352519) (lf 9298023796645367906344) (lf 5973352519) (lf 5973352519)) (node (lf 16577798375) (lf 972882534281707562) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155205) (lf 3457325) (lf 945847186716147748) (lf 1155205)) (node (lf 11216124826914795126824) (lf 1135009371618508858) (lf 9002893911361545863218) (lf 11216124826914795126824)) (node (lf 133605361361107) (lf 7822284274044454305838) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104396091565) (lf 1062957277017636932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10330573015638421454868) (lf 3424597) (lf 945863679390810148) (lf 10330573015638421454868)) (node (lf 35737953558569) (lf 954857684640038936) (lf 891816085681651772) (lf 35737953558569)) (node (lf 119311441748167) (lf 8855392031758801862734) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028053) (lf 9002677717688710758412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 2214830105) (lf 3441021) (lf 1044926379995037734) (lf 2214830105)) (node (lf 106115557187757) (lf 9297933718055750565916) (lf 9003002010946742485066) (lf 106115557187757)) (node (lf 16980353237) (lf 882810540257738772) (lf 16980353237) (lf 16980353237)) (node (lf 16980598971) (lf 945832893065330700) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1155205) (lf 3187075) (lf 7748479269057321205780) (lf 1155205)) (node (lf 33538393350181) (lf 963877534184423468) (lf 1044938474622779440) (lf 33538393350181)) (node (lf 14698537163) (lf 7600842279266732589100) (lf 14698537163) (lf 14698537163)) (node (lf 8121032745) (lf 111057050353712) (lf 8121032745) (lf 8121032745))) (node (node (lf 11745222791) (lf 3424567) (lf 1062942977795899428) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 981897981551394894) (lf 9003074055346641010738) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 8043618185729653817398) (lf 64327672045651) (lf 64327672045651)) (node (lf 16040911055) (lf 945866978798223434) (lf 16040911055) (lf 16040911055))) (node (node (lf 14698111123) (lf 3244381) (lf 1098989367538040868) (lf 14698111123)) (node (lf 136902151184567) (lf 954863182198259736) (lf 7748524331441874059332) (lf 136902151184567)) (node (lf 5973401625) (lf 9298239993616737894484) (lf 5973401625) (lf 5973401625)) (node (lf 16712130791) (lf 765688905688498188) (lf 16712130791) (lf 16712130791))) (node (node (lf 30239321546759) (lf 107214061027352) (lf 1098971775351783466) (lf 30239321546759)) (node (lf 516155) (lf 9297996768450533867548) (lf 9003002018643323879512) (lf 516155)) (node (lf 2097372) (lf 1098959680724262932) (lf 2097372) (lf 2097372)) (node (lf 68726792364093) (lf 828743699055018004) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13355901063) (lf 3375385) (lf 7969885233938512265236) (lf 13355901063)) (node (lf 129754989961386) (lf 927848737299611694) (lf 1044946171204288560) (lf 129754989961386)) (node (lf 129757137682628) (lf 7822284272944942678060) (lf 129757137682628) (lf 129757137682628)) (node (lf 7315742795) (lf 972882534818578482) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013756563) (lf 3547567) (lf 846774590507466788) (lf 12013756563)) (node (lf 7852204053) (lf 1117012565295038554) (lf 7969885253729721565240) (lf 7852204053)) (node (lf 102762974726248130400518164) (lf 9150666024534118629430) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837160) (lf 972892974609006674) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 85837127663781805736230924) (lf 3195245) (lf 1062970465587003428) (lf 85837127663781805736230924)) (node (lf 103916399648923) (lf 963883575726948376) (lf 9002956971651933814852) (lf 103916399648923)) (node (lf 104576584825608357357961242) (lf 666609717040283660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 1044912086343614476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8486322021408760414342) (lf 138551552344088) (lf 7453331375972059414570) (lf 8486322021408760414342)) (node (lf 141300197728441) (lf 9298239962830412316700) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892547) (lf 111057050353700) (lf 1892547) (lf 1892547)) (node (lf 141304224653501) (lf 7231871355800711905300) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11476885643) (lf 3178789) (lf 8117513229723985657876) (lf 11476885643)) (node (lf 131403384938639) (lf 981884785264377910) (lf 1098999263142838320) (lf 131403384938639)) (node (lf 113813011087502) (lf 8043744281021662281772) (lf 113813011087502) (lf 113813011087502)) (node (lf 68726792478765) (lf 972882535489667132) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 116558232961156) (lf 3260747) (lf 990893079265738788) (lf 116558232961156)) (node (lf 101717107957927) (lf 1080949679992307736) (lf 8707809059874974351416) (lf 101717107957927)) (node (lf 134705007206597) (lf 9298086860234290741312) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 1062970465587028060) (lf 16577880275) (lf 16577880275))) (node (node (lf 270359) (lf 3277173) (lf 7231952430489609371686) (lf 270359)) (node (lf 4094124077) (lf 6346436651858344083484) (lf 7969939304621831503942) (lf 4094124077)) (node (lf 68725718556701) (lf 972854491702034444) (lf 68725718556701) (lf 68725718556701)) (node (lf 141303956185273) (lf 8560136003903971360780) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 128105521160359) (lf 927848736091652124) (lf 9002920928561263624234) (lf 128105521160359)) (node (lf 15369674949) (lf 7600842277067709333544) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 860285396503117862) (lf 7852564549) (lf 7852564549)) (node (lf 974959) (lf 891794094777827348) (lf 974959) (lf 974959)))))))
set_option maxRecDepth 524288 in
private def p38741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20fe38380e30575111e2e7941f0d19083635c86e4804f17542ec85ef004e4c14302860721fa4c1c98481a5088e508417192c3109250f416894292516238447282bd107e210c1a8835d112e25848e98661041a1a24148922c9093009c98290fd0c0a50aa223c887109223a422388f92585111e443884911d2220c4218961004e4c1430492d107d643f401e86072612181498385ef0f7609341fe868d088e197c97548f9804e4c1430492d10c0e181498388f91ede0fac87e803d261217bca0e83fd205a12cc022816b28760402a14c027260a182496886070c0a4c1c47c8f6f07d643f401e93090bde0b9c17182d1205a4b0c94580d7008a05ac08084b307f9508601393050c124b4487e803d0c0e4c2430293070bde17642e981b9045208dca109428a89701140b580f8a89350cc441542f924226a442f444789b61354261902d26064bf406c84468ac71ee434644478bae175425984c30ac5009e01393070c1a4b44223942ea84b07cc11581b8804f009c87e43098bae174420a40278cf650bca1286310c220c2401354478b9e507e4ae899512950c2632f941e804f18c433d94250c2250bca10930925d601e47b78035004e225c41f887f06120b449454027a85e4bac04191d30cc218c433d94250c2250840d2806904220d4401354458d9a1a22a21c24f28831b2ca1fc65f0d1150be87e9425261250bc02082e7205950be87e942f284a4c242ec85d7005e50f617382d1205a035c945543b87d650741fe902d0986036497e54398cc208f4344543780a60144a1ac363033950ce4c28960a863474c115922ca8530934168942923a550be02b92df08424bcaa16c14901f550ae983824324595096307942525a150a611292c306ba4a2aa12c42725e50c2630493050bde17642eb85d50ba239cc17381b9205a078c0f482e30092035c8c282bd05764b0c02a830903ba0d7c01780bb033923e687e824f0cf600d498481a50bde17642ea83eb07f6184447c82e7251640b417180d7057a4b0c1a8835d23a601b43308211112e20fc470895d07fa1c5434648f98c0e43f416893088e1b1d3408b830e888f1c34975808300f2474c7b78447046a43f2223c70d25d6111c472884310a601e47b7942928551c36a1483eb0bde17440348029003a509447088e5107e210c47c894b12c250b498286050c0e43f49839309034a508432f868d08721c3423585cf082a102496f542da8525094470883f11f20fac2e880690052007420e92df082a11ac21c866523a601dc7b790fd285a0904916542d8cca474c03b8f6f11ca210c429942b80d2022aa14c03d21f9509e2139304a84b0fac2f785d100d200a400e94252612182c3039307260a43f432f841d28424b7c20a846b087223e441f887f12ba06e431e8688a84b0fac2f783fd0966130c97e942525be106497954258052175401284af028612b42e8801d1ce610542949423817a0672223c3eb0bde1754014802500f23dbc01b83fd0966111c96f841d260a181c98484d509864c0c2b1d2fd0ac612ba223c4b30baa17440148025003a105422392f3095e109c97e93050986181c98440278baa009c012860f261243f416882bd2515507e306930721fa508430493050bde174403483ef25e61b2ca0f868927ee10e2a10c237049e474c03b8f6ea83f00a400e846b08da105496f541d8bfe00ec26d83fca8371d3408b852ea83323e44ca884ea82f0544048541582161cdca09c1250eca504643389491321503e27e80fca81b1adc372540b8d720a1aa04c3c102121ce417e8765117626a44c341038f3a15c207ec103002e03f2347c76d0efa206a0ffc62303fe0c0c02e81de8d171a3c2e2868a8dd3501407c46e38dc6202c37454078cbe1a32a02c0d501a60672a01c6090c1a458a9fdc6c30901224e1e586c3050d1fce1e582848fe31fc440387f2800f001c00093fa909b2134449540192f24ffe4ca88f891db20fc47653fd88b645224aac995112d001600280010cc2083a48cc7bb0d1921164228918908321044aa48b1908a22c29fdc65f08714fe647e8985122d4fde47c899512b922364cb888c85030f2c14049019092240244cc88d132e22629fac4fb27e14fce79586091e69222e4ca888aa7e30fcc20153ef81b2139408053ed8222045401753eb8226043c01743e5878a0f929f4c79d027615c29f3c6e50c0a1b9a9f2c43f09014f8e1d083e4a7c3231c4d4899887b70ef41ed4ccd81ae0aea397c06300ca00ba394c72f0baa1ca2608cccd065a0c5c1948c10999b4f84666831918394f8618e833118112d165a293e106660c7459d53e1968a333418d8b58968b0cb418b832b16894f7e7a88f3f049e46f27a8c243048208ac7a853dd9e4a436411e90a8a7b7456486982491e654f668b390db04923ce29ebc6d30d9e4c3a0dcc1a503714f4e0d685dd0562078295dd29125764f4c88c82c3252d4a4694882d905820b5487753d5901a201c09c836ea7a70b1c16e90dea7a3431c1689216a5774a4495d53cf81ae00bc2f482bca5234a4416682e321b94a4688282c925214aee878928705a24b2290ed21d0d9e1b2c91f521da4821b4c99d521ba436487436992baa4371b3c365921aa79b0cac19689da80b3016402e819ca797201c0a28570a7930114080507f896e132483f423b84a2091c11d8f3ea78f08ec123824d2151) (ReplayFast.packedGroup 6 0x3ff24d8c0e30e0e0af24d7c97f0f9509fe1e5827e935b0f24a144285835a0a124d5c3c9292d26a61e59484934f06b4a534961852225824cec541282912ee26984ba933700cca0b4997864e50222b1c5f90ac5265614892c2931b06c49e749858b6252d24b9c24d293d25261de9452928f0faca38493790721b921f3c83707cd237e2fb942487bb0ef41ee4273878609ca108c1a90421083e0d4820e887b0fbc21e42fd87820bf20e5c1a70395071e0d381c68393069c0e441c5834e071213ac3c304e910e61f7843885f30f0417c42f787820bda1abc3bf06ad09de1e18276855b06ac15643d9877a0f621ebc3bd07ad0f561de83d487fb0fac1fe449387e2124a206c3ed0819123e1f8848e892f0fc424b449187e212422b0c5b10ac111d62da84748abb16c42ae487591be21d246ec8df11b9231646f88c490d3237c434418f9292063a438c94910e1242e4a4890a91a3252449b48679292219a008c8d100212226468888890b3234442c48b391a222ca423c947108d250e4a389429223251c4884857928e215a4b8c97312e124264b9890891eb25cc47a48a792e6229a44fc973113d247e4c6891e9173263445c4925931a2492479c98d11e525fe4ce899a92632674498491d933a2472464c99d119122de4ce88b6929726a44a5484b9352212a497c9a9125d24864d48920920b26a448248c79352231a45dc9a9117525a64b4897e928325a44a0493f930a24fa47ec98511f922be4c288ae90a7261442940b1932e02c2496c997125924364cb890c915b265c456487b932a21ea41ec9951079244e4ca8912900b26c44024951935620124a7c9af100925364d688049297269c40245cf929e173a43ec94d0b9d21ee4a585ce90f325442e7418f90f6063a43ac87d031d216e43c818e909721d40c740b190b602c2008c84b0021211e4238010907b20f40084359877e0d621adc3bf06b5157e2d8855e8a3716cc28d45198b66146228ec5b30a3911de2da8476886f0fbc21b443b87de10ea21ac3ef086912561f88494a0ff134483f54b3878e52ca201c3f308050f8e1e283e2a94706b4a5154ab835e52aaa4ec3c7293952a61fc94a8a8a31824a2854738cca51caa15c707285550761f5941c8613015c1844897877e225aa05c3cb28154fa630493f48b37166c9f4428387960a0a10fc1af043d088e0d78222844306bc110444987ee1122666c1b119990c361e4830c86230f24188431387920c4a254c3f909510dce1e3837286db0f1c1b6436b878e0daa0efc1ad03bd076e0d681da83c306b40f04225835e089215bc1b1056d0aee0d882ba89630fe425844ab87f212aa0ecc1ad03b1105e1fa841686170f24185430f87920c3a9f1c3c727c50afe0d882be857306c415c42bd83620af2113c1af044d10561fa841488230fd4208441387ea104a257c3f9095d0f861e283e0a9971adc9f2548b835e522a41fc1b1107d1c361e4870c83ff06b40ff54c98c0e1c9aa63c6b90dcd5316051945890c72634431428583b2077c3138284a987036408054c1816e0a0243bc877031d22564c688949253252449448bf931a22faa5fc6b90dc1465609c81729fbf3f7c8ca462b8c56188c3c3427f903609fc0ce5191817e02ec0174fe38bbe008c0ee4f5da01248f40a78f5c89a73f8c25c84d3099e41427f1cfe3098e130c8294fe3a0fa136c9ac4fdf9fbe3f8c26d91909fbf131c2618fdea97b0f2c05b940aa97706841bd812d02b14d7626d84c726b952e6059819ca96f181432b487391be21caa5ac1330f2e12342af54b38f3e0db2201c043080552c63118656a95f1ad435985ec931726344c554ad9a0a34342468d10a34b188c32944bba0b24d9425d935ea32b3f948d284c5232949ce928900f098a49caa55c3f70cee17b21b7c3c706dd52a606c84aea94f5284a5154a5a94a12f425a9120a94b4534264911ea94701540ef54a18c56189c40d549f848e094479244ad87f20364256549d8f3e0dba1f1c82f07c5526e1fc84aca933010403354978622044c033549587ea188420a5261a4b64984236926ca9274d1c9a6846d26ad52460d6862303b50dc61e38370a91f0f1c3cf8370a91b04e40bc548b8cee020c1125489903a1c443e254878142031a143c3cb050d082e0d4806d0415521614194838d821af42f65481835201b4108547f90760f9aa3ec955109d51ee40788070f1551e640f87c4a8ef0f1c37c86fd06e551d601b9470a8e706a40388210a8e317ec1fe48e9928e23a242ec94710b951be3bd84fd01fa1ca41d6834ea8db182c3f18726a8d71f94a34c4f50e51519e2d285bea8cb176c2ee87aaa8c703c40ac546181721202a2fc3c510760f8aa2ec83b0b7d516e41d83e492db266c4ce896ca8b302dc0635457875a515641783e4a8a720841ec49198bf22462a28c6052249513e86486cf223951363cc8829103550f641d85c0a8771dbc3bf881aa6db50ec30085fd26d950ee89285f9224d50ae07184b085f70f0417d5429805e4fac159830e91434fb40178135033921b64d488a08f37267443647998f361e642f641dd835a0772a10c3c5106a0cfc1f3541f878a0f9a9fdc6070ef2194a961c6af037a09d28e9c0c327f5127e3d0849f0ae125861e081bd0d5e09d40c582fc91f30114472d405005d225e3cb813306b121261e387a70d66206a421c5a10b79)) (q (ReplayFast.packedGroup 6 0x4f22b2bc077043d59564408841110650cc2fb82430d9a1a24b29c5c90c8112b628f84acaca3036407f564f8c1e13e4201564d808213f4aa4558d8c1e5632b25c3c707920ae4add86fd1b260b9c7064e0b9c16093c6b2564980924fc2b23c60f080559163f183b2ac871824201563f8df652a2b1ecdc12c7a37fc1e483c5058658fab20c71f076958fe1a28e00ac7b0f1c1e482b92b761bf46c98e0d05ce3702b1dc3c9079658e602a81d8ac6f0e3c4a45635877e1e544a556339176234ab18c5dd082a129ab17c1af035a0a0a253c4a70a651c16418864f0dc11c063828700ac5b1e543e3562ba0524becb14c2e721f1589e41b85c088eb02bc23a562580fa01cc2315623814605e2b10c1450f5215c2b0fc8290e3e1e22b0ec0b3016a00bab0dc5a12c3320cc2de5617825a1e541ac561587520f92b09c73b021a0bf2b08c3432c19583e143953710164f8aaa9c39d0412554ab06c835283d23e603b81af11f1582e6289609864e042439c82fcac0f581c127824921ad581e7af82431e695816b028f5304863c9ab02c24f04924312acecf730482440a9edd163250209047d952798f2656727d7d3db1f5e093c1218f5a9f5f49e41208faeac071a0c3e55601822e14caaffc7370ec1313e084810b189d038607080dd033957f60218066abf7010407d55f9802a007403355f78f2615e4a3c55f583460e3c41095f386560f62af8c3c9067a0f9aaf7c3c702720672af6c5910b7d57ae09c8370abd320e4a0655e7900e1e8c3d393e70bd9029e2d580a701ea00baac7c2230d76563aaf2c6c30186120aaf1c2351b89021605e8084abc3431c7aa8235235d56d608695b4aa230de41049510813302642218460abbf56ec95d55dd86b60f6caedc8c911a9576603b95d78cda088aaeac22300f6574e03b80c68cb704bc2bd94628cb319642e8865aa797201c9e555d1893214ba08ec8630239573e3058726ab6f1b0cadb55cd8cea0892ae5c0eb033e0562ae4c7930f8d571e09288671185546ea8d815eab4b56940ac55c5821e0c2aae1c28104324faaae0c2af232156fe05483a5291903d609a80f502e9225e1538896918b043446255bd8366436aaddc0d7056d55b608b8530918b16cc1df873b054e0bec4628804920b2414490956d08ed56e61fc83f70add56de0618286ab6b1cec17d55b3a3a6522ca6655b1803e03e2ad4c43f2b5156be38a80f12111536ea6d8156aa7754ec48355ad821a1ceca0a55ab90e20562ad4c807101615cc0c98480ab2f0cf4a0f88091016565aad3c87302b5569643888ceab47536c0af485b90c6216aad0c87702b1567e43987c4ab3b04bc2af559b832615caaccc08704c1553e0e6828305022054aa75597839a0a1caa7c19706214f2e0a2954f279556563168061082d54761cf951ca99b030ca66412b90b223aa074c0e90255564e22886e4aac70f1cab1559180825094017558f8cee1202ac6c50527e1562e09d859102f1562606b80feab0f02cc06355198446087c33b9518aaf70854abd558588ba16faac1c48d0ab956061ed815b2aff21c446d557da4763d6412590ceaa3b54741f2557b855e00baabcc135026e1cbaabbc09d114155460969550aaeb04d409b802eaae704f40ce555187125542ab8c0a504c955be0848124aadb1ffc28e556b826a03d40bb47ef9012203c3f7556990b2259aab3c209235d55963a2881a88eb1ac423a55638f460dbc380c7011035558641c83e4aabf1ac4139555d90822202aadc90110f155660548262aaaf0e5441083da885f23cc217551d8426201c405837103265472aaac5a30fdd554e09695518f2a0d6aaa7c83f06dd553641b85beaa9719b411055498c1e4fc2aa3c2411e955516410953eaa8720e43735541906e519aa9fc3db0f8e54f64bf88d4aa77249428e54eb905a53aaa9cc5a528b9029e05380f702e954de14082870d7a0892a9ac82d0b7d540e4169502aa670f64a98d4d9024954be9f58310aa5b02bc23b552b8f5215d2a94c0ed024104ae0958158aa4f101c39d9525821a1472a91c6a10dc5545e41b85bf0b1a1674a8b55219e623d2c1158f58aa3f1e8c09e82b506e553be357829329dd547610987f2a9df53bc4bb86d6aa3721bc4318120aa3305142b948778f3621daa8bd5090d42029437286e3018e1acc32580b308065456224846290e721cc4d25513849e3d2aa88c1330f2e0d6aa87c0b7290d543641c945908ba0832a85c05503b9542635b80b9281a031c22a8480aa0f188c0ee550582160492a81c5a30b7d5406097857d29ff1e4c2b054fda8921a32042c443010953ee05c94f98146031aa7bc1450f5215caa7ac0ed02b124e608f8869127153ce05b94f1814a031aa77c1a129db209c1ed54eb8b5e16faa74c0b70fe51c8e35187230fd1539e0a8900aa9cb04bc0ad54cf816e533aa65c0b92995538e303865692e325c436c54e18d5a101c23b497791ba25daa6fc5770b7d5376097812702b2536e3cd8860a9b3219c46d54d7880e10baa6ac12f0f26534e246855ea9a3163425454cf8d721fcaa66c6c30fe509d63588274a96b188ca5154a78c12188432b549f8cf60982a4bc84511cd52163c9855ea8ff1674a2e5471814605d2a29c8e910f150a627b80fca84b0144029819c908f211c43c54178c0a194aa0ac18f129d502635b8482a79f0f14a3f52c38986) (q (ReplayFast.packedGroup 6 0xed43d6868c9bdb00ec6b083c7078a23a41698df91c9e0ecc12d8dec9c9f1f8c6f6c9471be932667278de509660f1c1e28c991bda05c41da87e51bf2136c6c780d92791393e25b84c31bd259846fc459b9ac20f1c1e2859b1c9e3a447538de5098a363c0b583b49d4f3a4472783c7078a32641da81711bd93a467488dc69c9f371c7278e918582373a727cdc71c9e379464c8ded0fca0b1c6fc4c9989ae13246c78de9008a3262727c4c3097a37e43f28dec9c53174c2f18724993305ac9f74c958fc6096c1d9459b9b8e35842cd8d8f0c2a0bc41e383c907960f1416082c71b9e37e40b583b5076209546e18dc504d2324c64a832d0e3e326246fc6212cc9166e1628dc68b13162446f859b1ac136a630a81a70cba176c2e784170c363762676c45d08aa37b46ee80710cca156424a93f90875166ea228dd3078e0f241e583c5056e56ec15c80251b1e178c37e82271bf2370c6d4859b076a0ecc0b8825b1c5237b43dc8df48b3737e46f28dd31b1e131440983c7101a0f2c1e287ad1c520ec40b8859b1bda14343f484551bba15646768ca9041231da714c22904b637d43308ed112ca1a326d4cdf91b1e0b946e74da7911607226c5c8e72839237e2c488df0bfe374a46fc589078e0f246ff8df88b130a942c486030c025a022c4c8df1d563a442c48d8b1d223aac46f858905ce35722c4cda70b120b9c75a8f068b1336a4173803d288a185471483fd11d6239c44489411d6a16240f28e4e9cef19843444589878e0f140dc82e104523a1c1d883b3029205c43d685891e0138a626884c51dba1ddc7734da9a88a36a426284db1d6a3b9a6d4cda905ce0f1c1e482db1ced36a61e483c505ce0d1c75a803d03c6393c75381b9045208ac7058e289b4f0f1c1e482b9288a36a475a8dbd0986365c2f18da71b2a00f430a81e504563af2b20c4c307f93b6e1e383c507663b6605083b49b173ad46c54ed5910e3b46474941c9d7b3a9c0dc4e779bfe39da75ac3c7079237fa755c3c7079256ea6d3c3c7079659f246fc3c7079256ec74888df084e369a46fce91007a51141e383c907960b9c15b82b9004a178c37e82271c523b9c2628ea711be393a753d641110d3a4615283c7079256ecb408e5d85ce367a72dc24f0371359633085628cf301bc2ac843a8c2b18546b2966d0cf25a0c72d4de1a8921a2233cd6990842359430a96831cb918566f096990bee0694b268e910cf2359c023844f08b23a9c1f686152cd206e443f888328663aac2108ebd1daa197ca03887b0f721bd476d8ed10c1e13b49f84eabad323a9c7488d6708b63b62753ce911ace113c22d86792c9a3784b4c85f71aca59b475a8eab1d4e1b2c32f868912ce2224b4381b8acd35a1c6b24d678336031a33cce9107f637846b296690cf2359ab34cd65045259a46f08241046a3842748d6991aca59b474896991aca59b4213841d1d555a2e20e8e3a9c4f5a9c43f4d679aca08a4b348de11ace08dc713467988b6113c33c8e269d233a242108e90ac9b378401e82c305a23784b518d65101a0f2440b83cb00aa5a2c0f08e6d2d3e39dc2e885dd2c9a14143c5872a9db3108476c5699ad463594b458e751bc20b0cb4c4de1ad4637c46b2966d1bb210846f056a9909e5a9e9ff8438ad4735941e483cb04025242713cd65045259a47138e371c96384422d82351ad5389e6b282292cd2090411596a31ace116c713569fad065a7c6cd82cf1ca55a7e16d969ead4b181c27c93f0ad4708a411596691c315a863bb8650ad3f0b0cb418d98acf301b40378e192cf23a32b4ec26504ba19b4113569b864e0ce46254efd9e16135477e5699ad06398ab34c3c707920f2c1109669043d5a5eb4b85f70bea374ab4bce9b0c0637c2b4ac909124d5a4e0b780faad232104320568f821657fca08d41102415a3630587e10e495a262f18726acff5a0cb3f8dd31cae0b0cb458e6cacff59b4b3f8df1083a3762b3fd66d2d1259fc161968b1cea1074737568b83fa58eab43c1e32c7559feb41966d2d0e59fab44d6832cda0b4472d9687883a398ab42c2d11cad5a0e1e383c907960ae415b85dd003e0782b40c3c707923a8c6ff8e56acff0f1c1e48e5b1bfe3ae2b3ec077044d59ee036808a8cf3204c1e3881907920f2c114967b0bb619e40f0801d043d59ee1e383cb0452090c11b82211c2159e61e383cb2cef19dc0418226aceb199421c5673848206e2b38c5b5015e063ab37c5bf09e61702b36c3c9079659ae316806103c159a62ed801d03c158f6037963caccf1b2c34456658a3e598e02b8416acbf01c4332843aac9701bc047564191d20ff2b1ec88710ae023aa22c3c707920afe0718707057d4fa602493e89c1b214c045496b92d61b62705c3c70796595a704cc670642314a6e0c3c70796552a6b2cd651b81380e0b583b09c0317c4a224dff8dfa0ae26fec06d011d364e01280fe9acb58f40f1964b1bfe0b3c16182c905a2364c7008e031c1a382cb2f87791c1217dc703816b1aca00d40dc8dfd10a7214c4414e07878e0f14b2080fc9bfb0f1c1e5814902d63594047806900da01bc6fe8e070cee089ab2fd64b1bfe0b0cb2f8e009c17592c6ff82d11c1a0b2470182cf1b260f1c1e2822907620ecc0b587e31c155636024958cacc30f241e2877b0691597e1e483c506915976303872aacb70104b28565982da) (ReplayFast.packedGroup 6 0x5d063dd8c8eae7f09ec0ee801d04455cf6408836d06de09ecb9dc07f04455ce617f89a6ae434524123910cadeb07b484e56c79022202caaa568f8a825a3aaf3c8112bcd26b62f489acaccf12f4b7a54438bfa510ab2ac5f92d8d54c629e9530ac7717c4b33560783e659529edd60727b5580e40f9602a9df209ca7755af8afe56ba4d3d63b134d5c2630e97089cb700d472d54418be25102b38c3c32ce11c8e2d48722a9c3121ca7054d58af653524cac3c313295c0e11e9720ac7f044cb8154458c1e5112253c745094d585e1c49616895b139425655578342555aa3ac3eb28e90f9e1e283e6abb30964aec44f189e258fab0dc5532c35502605c9408ae6f4814134919eae6b08fc11591e6ae67064c0635731ae625ccc54f837b141d5cce1be839513e95cc65458ab7071227e2b97c23f04564782b96c421084e446ab95d72b05160a3c509572b94360a245185729836206bcb93c3b32e4b0eec09c8372ae47006400d94aeae4301b4330820eae3f01dc12a805100aa50dcb8ed537043d5c6ea028100ae33110c05e847eae2f010407f556d8e9a55b2b8ac61d0c3e206ab89c73905f55c4603b80730fe55c3e40a88110e1252bab86c05f082558c600f81112c615c2e3378448ae13199c30285ecae0f189420a570580b60672b81c1d30621406eb81901b05923f32b81c2e1059643a2b80c0ff02e95bfe05a819cadfb1074213912aa7174e2c20e841927714e2e9c5842726f95bee30b81c8a033406416782e72569406683d82d12031405e80b82d1059e419a80bd01705ce4a9a80ed6fb257a0b9c80e56fb85a20b3c84656f98e020af2b7bc0b90339274e0d1812093a327444e985ecadeb15644a685878b0e2f4e49f891697832c040778bd295ef2bdc07880eb16a12bde57b80ef17815bce15382eaade30eaca2a56ef8d7617b2b76c58d2dd756a42df56e98d06207c36b56e7907616f2b72c6fd0e495b8e03b8224adc3202c40887e8adbf02e4a7856dd8dfa1c9ab6dd5ff2db324844c34ee78ab23b9c33c56d781ae0402b53c0432d4d5b560fe94a2ada701dc11156d180aa57f2b67c16f01f95b3619596cb82425b26a6c83d8ad8f1ee438b56c58e2634fab61c269111d5b060128100ad7f1a741dd56bd8292023ab5dc0d701f15ae601a85f7048207cc0dc56b7a7fe394ab5ac5f703715ace3368224ad63216c08f56af802a0892b56c85f12421472007c55907de19e447f8901108a21e40078494ad570104b53c1fd2c895a8e02b9498ad3f18349f856998cda1aa24a6c5591b511d763ae898b1299568609795a0ad0f197c48b884511fa239c21d8001128d5a0e32f855908695a0627184029acb08f46b2567d9a1234fc1498caeacdb020c33b8448acd354f43e156538d4e1fa275ec03d1d79557e02484fb01fd25c6057955e91b30f744b888d8ac9b54f43e2564580aa019ab00c269039150ae1fc942aab03015c209555d905a169c2de55318216209419c953107b954fe41087932a7d52060d68204a88b13b420153ef906616fa9e4c04f03913c0646483589dcf173424a4ed980de3832768c917127e160a753d55d03713a46b2986869ccf01bc0454e5380de394a730c557091d394e32f84389c9f198411e9480911b22340dc4e138e9a5802447c1c9053e22bc4474e0787920f140f183449b63525c1fe4d9d83ca06e2446c88d1101366e1e383c502de381a6b6c3d91abb166c3b04347878e0f14b2241c189d616240e08e57059e367a0e0cd9d09d616241a38d6d059e35720dfc1a7037e07044234d99aaae212c4694d958ef651aa1a3c3471b2a366426b84db1cc2393c7344d95868e0b3c6ca8db105a2393c6de4d9589aa13246de8dad2cc20b0c6cd4c95834256021a3c8eb068e365447582cf1c2523ae12a8e0a868f23ac1a38d9905ce39a2475c34705a20b3c6de43478c0600f41e383c5192a36641fe88eb11120d1c114823707661f8c6dc4c959ca60b3c1e383c5192a399a6d4c0d11b510d1e301803d0c2a0f241e281b90586078c0f48d9b068e1de46da4e53846e0b3c301803d0c2a0f241e283fd11d622240dc82db03c607a472983470ef2398a727c3c7078a05c4703c7e5076936a637a84949b3b13ac2c48da91caa0b3c6ce4df9ace2253a6f6c7e11bcb182c3964da989d616246d44dc78b12370e1648e569b530b241708d989ac319843464ced8ef61ca22cdc8dd132513ae2c48dd30b3613ac6e48dc71b9e0b346fc96611bd2374c1e483c506921de42148df092c725a44b14c99872a316a275c5891b8e374c2cd8dc909d6379406886f51ac232641e383c51b52382c1d983b11b8605ac0b88d8f1bda33b46fa4ded80763264409880d0cf617ec3f483fd11d23a9a6d4cdc70b3637242758d6119320f1c1e28da91b1e3b6401d8d611da23a444748e4e9b53096c64c83c707920f14022816b076a36a470383489b531eb46fa85fb1b8e379437a8813101a205c38487e9285237e41f58199101a0f2440b83c50a5e0d1407c8349005a00ac00f87510f0a1c5c323864d12d236a42f644eb9ac2204c1e3880d078a37b46c7804502d603641d883b50202096c27884eb0fd137b66b08c991bda3a9c768c2d31bf13a9e4b283c7078a3a4470583b31b861eb43f18df50bf6198434682311b893a464b283c7078a08a412d82551bea370c2fd86610152)))) (q (q (ReplayFast.packedGroup 6 0x10c020960f0c222e6c3bd80eb28d55efe3bd8610af6b2fcc632828f188a5ed432c97bd8f065eee40585c083ff07fc0ce57b5af6a0d3abdcc05500a60c4abdac0b718ca0c541ba8815164a0d14bd1861100865a9c03394c1003a014ca9b835d06255e8e385871d0e42323c63c95f501de235c45c82ec931f0c244c793cf2f455ebe8a582c721c95e8e04885d5102a5ed432682012f465ebcbc9954f06220c341ae97b7821e0af2bdad7972f665e8abc9d79318a60c5c63357b3865e0cac5f4575ba2c65d6c89a57b1968a0734bd7d7a5066658cabd6c35d2dc5263e4c7809104061964bd3c783287951be58a8291160951ae7e68fc508363f0a44cc8990391457603384d790320074bd3942482571844891841b22ae51aca37915d1fa2135c4cd812b28e95e9ebd394c0af5709a45f1544f8606077a4c7c09104061824bc386590d861e0c4c786cf2f06513c8a1975f883644aa4c7d451131e4562048d75f0122458abd4c4b301f95d7e366975eaf4f0d8ca9b48f186462c7458b8311020a045c59087370a7a23c2217c42f120d5e9658d829316295e8e88186cf21f123c620394d70a3a24844785633af42319ab04d6092c660f62a01d4030eae459abd0c293188d51f6019947caf3f5e6414d8c5d080e3182bccd79917d551f6b81947d2cf55e76190832517d1263e212914891eb1d9447a898eaf370d8c03f9536af33101c5f7577b9022202cbbd5797960a0a6c58d579586720cec5f45793863a0cb4625579190320aec15c835f01b60672bc7c59d2dcd5e3603b8280af171cecbc4c4070a395e1ebc3829305362f8abc3cbe9052230f2bc2c125020a04241888c50ac1706ec0e6960aaf0318fc5f9577d861e1c340828c810a820492bbdc7130e2231e48878c8eaedf323cbb3c5a30fd15d1619d8b24ae8702e4362574198ce0a6c5fa461984f62044405881507660eec09c861904fd546e63e871118f5443e2d487e88ddb067ca8d4619a21e0dca265c0a307750c262e988111016132c18486190dda091c1189751222a43c4856860700ee1fac88c822304f6425c0f597412e865d143269772ae8b091c11890ad0ba65d4403b822304f6425c0f586c30c0e4464408880b0fd630d461187b92226114cbc2910aae87202c1f08c1b0c9a5dbaba0c2472ef51bb640584cb061218641f088110dda3194ba183cf2202181c3f5974122095d0e40583e118ca204488a86070fd6323cba18bf30c9a5d9c6465743a1e2202c1f0832918c91bb6405861907c22044367977b0122181c3f586ed18d20f3c87c46ed8c0e1b3c37656c78b5e0402a29cc670f6b0ccc58d4619901618643039115048e1ed4ba186072d8e44526e8c0ef17291ed630c860701211866408880b0fd6186412387b51ba2323c3dd820322c93746408880b0fd618643da82030121373639c876481231b3c8a3408d8122000404647b5848e202cba2824710161b3cbbf86ed8f76452a30cc81110161fac18a911522325df4ba8820310160f9440597810c3230d414a8d188c33202cbc08231215a174c03b822304f6425c0d386c30492182488383eb1ba237342f786ab0cfe1ed43dc87af2226114c8859787052a028c5c481a107b2236c46988711296057c376861928a65072bc3ccfb2f0b443423691092f07015ca4a578185321a0c14b83e5183d5df6101880b2efa323cbbfcbf705360f94634577d8c120c5440587b50f725dec5f99743051e311405b9107018e444c2f7808708a6028c8858b9b0cbe068434483d912ca236c4748871283a057abbdc6cf22195dde06480f88613132c88b97770612440c16c9166aef30cec58d57778c0e458a184c4cb0612080c8b15757931625baba7d7572bd65d3c5c6839518915d5ea608c4906fa30eaba7c37103260a02184c81110161fac88b83092eae5d44405829701465d3a184c81110161fac26591172e8a445c184829b071e2fda184d403224a458ca2d8be9052230f436186590f06456420d830922695dd6bb89773865a0cac5bd57719a2e0ccc5ab576f9a321c4468b56c7871e5b1c647576d8e3a5dae1c78c8eaed30cac59257678e220cb496457659a2e0a2c65b576385320a34652576198660a6460e575f8da64522badc41d2249316ebad838f06ee316abadcc57070631a2ba3cc672e7b0cac5935739971a0a4c5c855558e2a1c4c648510f81b60aea69fd7392e79132e2ea85d31022202caaa86d32eb65d1cba88247046242b403b82230d86109c883860f07fe116422787eb2232444c88587b91a7e34c426584d9097e11b48888fc1221e12b48845747aeb61b4c408880b2e8e183c1ff87eb18f2323c2108715223244dc3df805722c25c1c22c97598172031aba3c6d32e8e5d62badc6d30ba61744408880b222e5d6c1169751217e01dc11186c3084e44943078459089e1fac8b3915f227a1ef4698846d226a5d7602b8414aeb71b4c408880b2eb6183c1ff87eb22ce31e438a8c8eaeb7109c8925747ad8e5d1abacc427220d5d5e1cc838b07ca3462baac6c32e0d5d4e3dc8c8eaea35d4412382451e6d5d467948249222d5cfe2e985d12e7d5d3e14c83e52e9b307c1ce8b82ae970034047574997ee2dfc1ca8be8aaab4434aaa824722915556408880b2aaa4524366910d2e8f202cba2cc8f2e8a0e3c1cd8c6527c62e6aba2cc8f18b20df4ba1c3e518c9) (q (ReplayFast.packedGroup 6 0x121c4058be90342537c04385bf29ca167422c93170b1a21ac4388bed17e224bc4d195f70f2604bc261855e82bf021cbda80a316fe202c1f28375062a537ca1e8535160a067c07595a3024d05760ae817d02bd5ede01c81b8826b02dc2eb8093013a04d41a257b597e62fa44138315010e202c0518b7f03420e341ec88db10e253962df858d0aee53945f8413590324facaf7819d2a6e04d40eb802eaef71c2cbbd57a38aee5b9a433c7671322219c093c12702fe048abb9c24304824f6cbaac6d31f4d5d0e20e8f94ae7f06140ac427f9022202c40a944f04fd4fce2a696e6a2bb03ac3d740bf882a02fc1404309af920184baa412b90165ed4a0f812b06125ed48ae80632e864fcc3048f370ba61744be5973f0d86105420c97d4ae873cdc2e985d1040a09ecba153f38c624fcca28573f8446020c231571f8bae175440a831118b25edc1864c03aee65fc2184d15d2f6a04ac184803f018a300c303864d04025c7cbb8976f2e7d300e8ae806302565ed42e985d11016205410297a32fb65b4c60197f5084e5f0c30787872ee15f6e10286c304f6105460184212fb55fd688197e7846242aabf2c13d0e5d443e40585550b7e443cbe8c17107755cfe5a285d70ba65f94aa754038c721a1a8aed7b50256202c8ae941f2fa14576bda812b0612202c01f941f148a500c062915d0c12291436185d32e7e5e8cbe197832fcd5c7e2eb85d31032440c882823121565b8cb8f835d11f25ef686e82d31f7d500e184812b2f6a00fc2eb85d3148a0244bfa940329825dbcb718c592fd642960fb81eb2149500e2e9973f2f46300ca01860f084e5f0aa01cc03101620543c386112ec2500c3ab97bcafeb00fc40c9103046242acb8f8066afe72094a9957f19a2e0c746654cdf99be0ccc18e8b4299bf337c18d8b7aaee35dc414c828d2fe15dc6bb8828b065a32dabf8d7632fdf0ccc59653d7a7ae4be436692f6afdb5fb414a833b16ad5fb658783391835017602e81deafd7306c18b8c0eafa714f42a18b66aec35d8414a82971a2d5ed6be997e29e6f5ed479b57e9aede5092be9c3092fa604ac01f82030c12206403380572e3e5e6cbe197e788325f6a9f9c24927e55f9662c96e2afc7174c2e897e1a8b25d0eba180c6aa67068ca9957d382565f849ed97cb2fa610ac7d757d3afa61744031812b2fc24f6cbe584212faa1054b998819278a5bdabf0c3091016170440585bf2fbf365422c8610afbb44dc7e282d321c55f0ebe19124afb742c41189134afb326c418957d7afae4492badd7d527b61074bad97d784923caabeacf2d049244d2be9c3090ba61744be786c50172031cbe9803f0baa206440a80670696007ca128ca32f715f4e05c80c7007e019c02b847f08a64fbabe7d7cf28b15f3605b97ccafa3516452257cf816e00fcbe6d64522b95f2e8a482491e615f0e11890ae948b291414c828d052e2ff2601d7c322c529165228c1b0516300abe4c06103b9513e02e944eaf8f456411890b8af8b3f443668fd29e6f42fc1178f36af8708c485e57bd84624302bc6c0bb2f195ed612482311e455e8e8a4979b049209ecb698f30ac1320940d19608af37452411890b4af0b0f642cd8764a21f2044405910eaefb1c4c0778547210d3366085810919b15b1638896c4aedf064cbcd8280aecf1d84ba2c9912b87219c09255c1828a04ec1dc53c580be149c20b4dcb86260d2a651c35f0579316662c81972b85316640c8815033a57041894a45852a0a2465148c58d9a4d523d7c8c50f5d263e408880b2ecd231636986cf21151ebe83c86cd20ed1d4e0778713211a1b3484746878d061c449e2412b8612263c09584d718b20dd440a88c5191a1a1c1008b250ddf20940d183390a920f6446b88632f091a1e1ba8c59118a32341028055164a06ec41283bd148a29241ba85ef0ba21aac40a81a3067215241ec91031b96440446b88d30c66218c45c88bf10da0494b05818b188a078413b977d0cc25e8c882875312961ebc37794470d0d231640588150c9a1e1cbb488c498b3202ca0f8bf318ca0a3c62286c318b23234ba2976eaf470a941ba870b05d15dbe6468bf30cb218fc8804c5998ca202c40a8c590c0e1e246379783164a0cd487a84070aa2320262ccc6506ea202c40a878706522316bd18b2489af4f3c632412b931e0c2418a812b09ae0cf41a18b251087314464685490212202c355946b024a048c0cf80ef173631e41d683a11086323c62c854d103a1e544628c80a8d71ce442f88671176264417d82a718b20e8c6479093903a1c443b044d786ea319426b8c8d03fa2c9441283151022202c40a81a30a920f6446b88631172049409381050212314418982a501de03ac1748c7917361c2c3888c8f0b5a1fa226bc203062a204440588150682314459297a30212068c3c28535024a218c46b96372edd04ae4c7830921261964184898f21263234bda8bf30ba6174431f812b188a542c8528269217a0a86afc82228257458c1e682670d8602dc15088ab12aa51ac26b915d2e0e010c01f913302563cd2a35d73f2c8a42f401f97031e69424ebde97b51022202c19f89a717e651ac8495791a2ae07b48505093964a31442ea85d30ba220643628c45017206f4bc89093054e31641d08b9b01d63edcbe0c0410dd151ae592881110160cfc4d386c3016e135c8ae9707002a) (ReplayFast.packedGroup 6 0x17443628ca5192602e419380c72da6475a421c0650bb2205418881912e3e174c2e888c30d891bbe14c828d0c723292205c85b024107262ec8135101620540e48b250dde0c54101884318ca068c205834118a2042497f87850a6a049443188d72c6e568a97fc7210e3a5db463c8c8f0a8a389e4109532935f068c075838d2d92049a205c1c90bb204d459286ef108632341a481c90bb204d459286ef1086319441281a303fa0c540f1812b0ba617bc2e888152ef6230c362975d04ce530414f840b115a320444097b72d1d230e03285d90bae174440c880b102a02e42e097e308621cbc9f5888d0625210e18a880b2c220cf442183e48ddf176409a81c9164a20444058815283e31940d189af191a0ce4bf188c3040a1bbc30383750fd65daa461cb250a92009c47881cd2c16314446181092b8523c6062806500c617642eb85d30ba2206440a88f10d8926be0e4880b0bb2507c6328135164a2054326878b0f0e14d4390871d18f2323cbb480ef2bea536409348f183c210c439793eb061e223606f819c886302e447841c9911a072447a843091ef26bc46a48f5901617042df97e308b25dfa0e4c5d9026a22340e481fd0406174c2e8881110161b3c36985c10b7e5f8cbef933b11ea1b0cbae938908b210649b448f585265b4ca81974e8863176409a888d0392209c1e681fd04061744405881508625e9459394530d865304bae88f50a6a14f42a185bd16422c7c29584e709d2184247ac639062a20541a4840b16421cdc47a94d6886317640958135111a07241e6843106921744361975d03fa53041018315102a102c47b85490a7e320a47bc6c311ee1b3431c8c7119062676203937a91ef1b0c0d1899d18e2320c08594d711ee04924cec827133a0b8c1708866933b02dc40c97f3020a0674bb7932c886307240d185d9026a22344138293079a07f410183150ba6204440596330c7217042df97e3133a5f7cb698c43265a5d3c2a685a701fa310407787ae881707f42ec85d71c26045c18980e31362086439741c98bb204d444681fd0406018c0f1812b08620d0c0e48e270da64bfa0e4c5d70bde174413386c3016e530414e975d18ba22ac456888b110206e401c80352c820724366840aac83206447c87aea5ff174c61e8e270d9a5f8c8d096d304d2481a218c5d9026a223410184312313202c1f297e328ba5f7c2e044318bb204d40fe8203062a078c09585ef1636319c2a486391c4e099c361829d18ba22b42438881037200f401c843111ee049a713c5d3187a5f8cb6997370d9e46ac1349212911b176409a888d0c9a4f5c44685d9026a193440a880b0f0e1c840958205283e174c2e888191c4e2c6c16d831b1896073436280b92fc616fc3d794052cb1389e71381cd06560c5c58b4e2786565e92446c88d27ae176409a888d040a202ca0f97b091e301d403c96f7278a11fa446c6090c0e202c2ec941f026a018c0f1812b0bde17448c488f1111a1b3c2e092d5262600f420c81b925ca221c20b851f11d2590497f488d8bb204d4405941f231223c414985d9026a080430481e3025617bc2e88e270d865d744464e278bb21824405813503c604ac2e985ef0ba21b1423597e325f216fc96696d308a6389a478c29311e2121ca298339188e1b0c6385453af4a1b0c58e51898bb204d4405941f0402174ca2997f50d9e121cbf1918918ba1b0c61e96d304d2475abfac5d9026a08040f185d13012099c361829d2eba22ac44597f4b013202ca0f85d3187a5f8c8c196d32e7b09a48e854539016507ca2948f1ae7a0804318881506725e9436188f0b00f30f419c8b149c4f4ba48e8865f00e2389a47bc86911ed389e01e8e27037160167ca980388423e9ac00c11706215d562a8878a9f275d547d94f7389ee5b3a79ec823132d369e7da82dd1ee5072679d81c91f25102e79e81c91f2910266d3887e8393102c20481c8afff484c8f8841d23e95d0e7d997431f195ff62a1870f0ecd0016002868caff709ec90386d324255fe622c945cafef1984344800592ba259c4aa8889000a06e2446d2cd2fea00f444657f5a3064b6c9e4c61b279104d609a97e2afe3037c65157db83420e544a457d592622352be1ca452f0e2fcabdfc0351a7e59eabdac035011a34fe42981b8826b34fc09a415f90160f94049816702bd5dfe3c197be826b04ac09a81b3026a04ac121823f10165dfc60d8087014616fca818b890aee163461a81a1185e2084ad3c12f2b4e5722bbfc135025608fc121880b0532021c05185bf2a062e0c2bb858d0b3a307c60c8c15103e57244d1887102ba03b45844135826a34fe40583e5283e16fca1e8d9508b25ed4308427f88a611fa0afc80b283e02dc13f960e826b04ac0af81f1026a31940518b9b1a7e568ea818c8e9a7f06840438d3e826b540c095815f03e204d414d97870d8631742438c6901462e441dd839b258104d6a81813502be319409581f1010e323c0518b9b034234fe1ca894911b621c440585bf0aee1674ad1815c826b5e1c69f813529cb540c1dd4d3f901634fca81977e9a7f04ac0af81f305365e1c3618c5d090e07940518b9105365f0c1c48c570ba634fc8d0919f0f765392be1c80b0b824cb4bdac7830cb1568e0788c78a9cb181c8d14d3f9022202c69f415faa06202c0af941f17ee028c5bf974907762fccbc386c317d6))) (q (ReplayFast.packedGroup 6 0x23debf185350aee23dc2ce981291ef2074387981711ee5fee12197fab02f2ff419d886701da55045d15815994a1c3c64f48f7903a0e4c0d188f73005604e64f8295180160460859532b0131c4438a8caca8a304acbf9812b2c4e202ca0f954d2ac23654ad586b70d72174cc0286310db6192cc049451048608c4bfa8715301e0a24a3f8c2ab01f51fc65654518c965144144954128fe03f45e08c2b301b1c5484754518ba230140d9914928a25d7420c9134b013365429a9808b017481c1159148b0130dd42bb9809048608c438897f5afea4f62c04c3150e22316640e8c590ecd5cdeb679737051230ac38a96fcae6f3014b9b8cacadfb03bc30c96d32df96016bb9812ab0070e4c19c8948ad5b262c4bf96acaff74f6411897f5ada64302b56c7112d592cb6bfa829505122cb2bfacb0705162c2223bc4070e7611da5c3c0eb170d5f8ebf1829505123292bf1cc0505163072906c22b04864832651c819102a5f2420a8313003e016c65155ab82563d44ad557dd90420e3ca9955ab825656ac35c97f52fc65fccbee57f582565fcc59357e382565f8cbf9c6492ee55f8e405941f062a04acb13954d2ac20dd429a95ab0aee5504a3f858d173a31ec64497df833e03b4a6e5737ad9e03bc38a9736afbb2fd4633828f188d5f0e1ca97f2af0f4bdc96d841d25991ed619687b4ab5756ac7a8812aae934e2c9b58421268d56ae09586b92e9e1b8c31897872a9a589c29a95ab103a55042ce97c31636317c5c897952e915f0e40e97b1051e0cd45c68c412e9303b43878866ab572c14bca85770f5a55042c6859d2e9256aabc3c12b2e9e1b8c318880b2ac2507c1ba85bf0b8214d42bb8315103a5504a3f858d0e221d9c4c4897f0f8a1e4c5918c77173203b443355ab903a2c145bf8bed17e2067c07697fd025e56ac4c856f5adea5e1abd8cb05051e2c52bc6c0a308d15e1e8a381e5233d5bd60f996f49ea3192cbb94f379ea23cda62ccc590f955dfea088760aef70d7411057738d361b8abb6c0ed0e1e1862bb5c11706255d3e34d812aae6f42340f98fd4a9af4ee40f9914aa3eb2cd41448b0e825704ac2e985d129ae202c8fa812aa8df51bc14b828d160d5c7e086851aaa6f5e34a9b4bd181d603bc5e856fd9faa090478f4dd181d63742875c1cd0409407619f87868ddf04b4377499da03a26748759164ad9340648a58fc905a64392b56c7c30ff61d827a0d6ad1e4e08ac7a056ad848208bc8554f93825a3e4aa35cc8d18a22e6c084946b033e5ab2795c22f1e55328e651819cad5b03ac090564180ae11fa875c2d305ce43aab19c41922452f060758bc0ac1703bca9dc7130c3111dea9d8476ab87123428d54db847e091479954d7a3e21b12a29d065228d50be0858f3d271350bc09252d5901647ba952c59d0b7147d605b91ee924f0424203873b0a3a249c495890910d253840c08124a10b107484251f3880e1cecb568122a3e3202c05c91efab0a031a09bc025026e5c028c4d1f3083a47ba887d38b26ad4196b7e911c9e7b15240858f3ca02f06441894f9582125c4a7c9c0eb0ddd3cf62038da78e6e147262cc97f1311267680e8fd091e3405cbee46ef833e536c09046199fea08ac7ea43678c72152479e41c9af862914bc38c65051e311209acb1b162a0a4c592412b8bb204ac40581351f26507a095c3670bb204ac0e482410486174437786c32eba3e5447898031f650d9e47885d10bb204d437786c32eba02dc032806306ce04ac0e4822b0486175c2e988190c3201dcb7188f90e5e04f40ce80db27da090c4ce8b6316e6101c95282cf20c9267614c8b4f16a6121c4ce48f18bb204d4377812b03920904121820311e11bbebf185d903920d9c09a88f51016507c095822b048608fc37748f591ea0a3414c8b2c91eb2d5c1458b3491875dbc0ce43678bb204d41b38f930ba2230c36185d9025604d40e4824304820d9cbae820311ea60147d948f583fa530403285d90bae174c03b96e30e5e04f462c88f506911bbe2e985d10dde1b12461c367039217640958135047e090c11585d30ba21b14bac86ef8406019403180b90bb2175c2e985d11032204440596d30dde47a49098427085610848f8920d23ea183cbef8431082e4f143f4872f11425bdc09e83b886cf0d9c2ec812b039209041158243026a174446186c32eba4624478c80b283e02dc303864d040253046d380650bb2175c2e988191022202c03b96e30b821cbc09e819d01b64fb4887836e9187202c2ec812b039208ac12181350ba6174436280b9018e1704b6988f123ae0814461864d19bd4626102827b0c33484c8fa8421240d0d9e30c88f50c32176409a83671f27080c8c44843a80a0462377d6d3240d0d9e30c81c90bb204ac09a82031f261bbc1a494c1016e01942ec85d70ba65dccbc696e327d60d9a377c1c90bb204ac120822b0486174c37788429f2717640fe813490b7027c9f543679032205418983670339210e7c996d3242518660e485d9025604d42ea85d30ba2202c40a941f108619343c58787040a1c7430c86c5017223c406346198456090c11f827b039a18648f4484383920a6414685d9025608ac121813510860814bfd82051016507c37785c111e24f6a421c80b283e174430482011086216c361975d168a4b54972841925f14bfe39c83270ec9216e405941f0ba6) (q (ReplayFast.packedGroup 6 0x1f12c1cc93112a160de634829318915696b0b8389025a5692c1ad46701f960ce84698318c3a1942c17c6c70cb218e4846582d85262e32c15c6390ec560a6620829318bd609e19e941eaddf311c1488bf4a9c331041488bec98db02bca704b238d7e5bba0ebc1d70567202cc0d41d783ae2c8c09586b9148e292ca4186c318de1b0440a8c6d2f3632042088b2518f214dc203961118ca042c0d182b318a20c84bd9c73b27120432159d61118ca31e40e68341061a0acc077832b2e2e4092bcdc5512f7531b6636880b0aaa1702636c6b916462c9435c8b23191a31e40eb812b0d7a1b04361880b102a151cbcd8c5118da5ecc0cf9467173531b66468825103a31946368c8eaf671ae459184d718f2151c08487392f655e5e40a9796b04b2e6c1ca8c8eb02b2074387876098db323426b945b28ae51aa26bc3150672135a591c80b3036202c59185350b812c8ec0a81d7101631b42e086c10d86154458e8b1f08222c8424386c3163a101c4dd9791016e206440585bf018e163404b8b230e5e1234070937298db202c2e0950303ae605440594670d821b0c2a884112c2231b2c10c8192e3531b61dd80fd1ba231b4085982118ba2e4c413982386565b2ac10c487080e416a636cc61172e32146368395090e40f2c0fc38f303b0e6c5c8581590166054c0dc59d0b7d605609581d7302a5e4405b880b018e170404b89bb2c6358c42aa58158d721b0409581d70ca25e4405b880b0b7e47bc06385a50b82025c04f85552c6200b44f58a3b01f603b43d756318d862054a4196310e5d6016c028b270a8a31eac02c5493009602e0848739033e5ecac02c543163d04360869788af9f601479e56cb83465b2abd9c0ef0e265dfabcbc54f2f2d5e7e1fc83f5147e384c515579b839a045cbae83132f02384ab65c0eb071a5b2abcbc49b022b14bc295811508295e561fc83f50a553826b4d8e08af0306c41fc87070bd95d064dc89bb0bd929365268a4f0bd928d651a8a370bd928e651c8a3b0bd94c1648594e086130c8c6e641d78d7204ac36086552f9e5e44361880b102a075c5258b2518de2fcc632948303460cd41849305190214fc0858407024a217c49085192e825e6c63c57419016123464394518b1a16faa17c58d0ad90c2635c86c10caa2c9463297911496520c5f9833503461b0c6378c8d0a925e04412942f19020c24ba78c78942b00fc03341d78d7204ac36086552f9e5e4436181d7053618f45198c5d2906121c50a930508225e7c9bc4a158d865f3c0eb829b18ba121c09586b92f2e18f436086552e825e541a792f683af5f3cbcb86b902561b0432a86c3142a075c98284112f322fbcbd994510aa65eeaa28d7cf17da1514bdd810b0d862fac24392db17d2068c413881110161dec077812110c6235c1ec963706ea0e345fb8b7f0b4e1fb2982c80b102a15443c2878b0df6506c1a241d7af9e2fa4413812b142a5e5c35c86c10caa1b0cba085492f025e540eb94510613153424d930528360d320ebd7cf2f2e5d04bca86b92f021b0c5f5848702561b0432a92f7069a075c20885553015075e0958a15016e205408b83090a661c1c18981d72fe75fcc03343098d7a1b04361881506121054a608313003a0ac411251a78e7604344088815124a22fc8d3580b97ea2fbcbcc97810a7a4e12a28cbef28a2601639b8921130e1d92bfdc6fb0f095f3e40597cf07c95fce01f80c6afbf17f40dc57c78aa21702ba7c0ef2e9d5e0631c9780af37154c38d8784af2306bc0d694c08ecf204440589a70ece5e42ba7c71310cd5d366e88b1f01e22bbaadad3ed0a611d9e0f98766a34f146cada848b054a1c223b3c1e5234d1d8e3b387f70ec548363f28728942b284c50a9482994760546534c2d851e3102589d20d2f3523de38787c48e471c4c3888c2c8d331c4ca8d412b9022202c47b872311ee04acba797c70d321adc35c85d50ba2204440596270dc6181c324864b0fd615546518b2c91ef04acba797c70d3223dc35c8b3905125d3458957c78d3223dca818b28ae9b192c3714c1f80f6088a34cd5030d3223dc09586b91832192cba786e298333064ba6828b0512307aba6cca7052a301a60ccc4917ee0a3c634469982565fcc09596272a9a558435b86b90baa174460c86990b3e1b8c2aa864b1947542c6514c19901604ac35c88f71832589c29a941f2ac255346ca85d32e9e1b8c325947f062a0dd4ba682892dfa30daba6cc7d191715dcaa0858d173e5f7c64556fd985a5b3c38996fcab574eac9a8841d26e951465f58bf51e7a2fba60cd47f0256589caa685d10d726014325950b0c92181cab088f70d6e17542aa8ca3189232ec60c8c069947202ca0f881507460d2c08b8ca32fb214ca906c24330153d4690697c6983332bcb6780ef03661c4c7ea48f782561ae42e9880b2b565534b1385770a6a23dc60c8289300a18c430386db0c92192c5968b112ac2507c1ba831517061c3ca3f8b0c88ef043423b4c1991ee04acad586b918323d445964c1991ee04ac35c96270a6a55342bb95ab0ba6202cab0941f06ea365418a98050c621b6c3248b370e222e0ebfd8c5891ef04acb13954d2b561ae42e99451300a18c430386db0c92192cbf188f705120a2c5c1859d18292e0e40e85770f5a1c3caa0858d17065d3460c819f01da60663c9812f302f1f14c09c87302b1) (ReplayFast.packedGroup 6 0x4242a891f3021909fe40588150aa25fec08a41d7ae0e5e04299411380d603a408981238aa6589a089c06b0d6a1adc07481d70256202c08997b1163a2c7c58d950328b65534b13941f165236542a887831642104438a840708064e2c9a3411380d61ad435b86b301d2075c40588150246507c3c785452c4e1544a8595d518861044089827f0ece5e7419a8c4a8ecf1d9c1478c5d1896101c0de918084ff2fa45f18be52f320c848c08269239d044e188819702265fca091c06b0d6a1adc07481d70256048c3c796270aa21e0c3bd8411080609fc8874767821630f461f8c3903465eca13fc1d70e2a540c60c412380d61ad435b80e903ae04acab0833f03b6048c13f85452ac20dd418a86b50d6e5534b138d950aa21e0c20886e30fce100c6458715221d09fe6208c6b189a5534b1381bd1b2a5b3c2a8841118ea101c8cc8fe105ce426a091c0e900d655840eb8bed17c65534b1380ef1b2a5b3c3c196ef0dc61c543f38bf6821b28fc51e94ae80d70acc0358b2503ae03a44058c79024607246328767021a17042a8827e821b3144190810918f2151463785c10aa2320439d810d125621a4a3389d301da2e6a3b3c06b164a31e409181d70392292c52380e9025620644058815068258fc3b386bf0d7602e42f680c70b8200fc21889ac8ecf01ac0748c7903ae048c0e483412f36320440a963f18ca292c523880b18de5c1c20380650ece4fac3979467061e035c6e89769204910b6203810b0a8a54b4483886311e6249408f842d098a14623b3c0b3012e031a091c1d700d63114074812b1016507cb088315067e2fcc62881bd01de04242a2812310be22ecb098c810aa21d9cbe1c61d0ca95eae0108414988731845f7828f18855d260d0838d07b1443eba4910e8417116c37140e99016606c105806b164a075cbd580e92a822bba074c6b32baa55342bb8b27163e2044074546383420e544a4859b302903a658d81a1104a1ed40788713071a0f6446b88db117221c417580e928c60a9458c812906e55eae105806b164a55041058b2700d62c94b1393cf28b655346ca8aef163e075c58a80fd01e21c4cb77420b9016606c105806b191a5f0cc0297ab2a822e72bd5cc672f5631eac0fc12f10955eae195946b2f555f0e1058c7b00d632340eb8c4728b65f0ca2b8c910e521c54077954d02de5bbabe1c20b18f62e74076806b191a516c0eb8c4701fa553490696ef0e2a5eaea818c90addf075c35995d5279e1ad47fa82692dde3f94af896d48417082cb9fc80b28cd5cee2ee85e30d89082e159820aa8e703ac1c686989157042c2a497c28d33067c45583d88417540c10544d783fa0c4a105c20b09ae1ad435981d70256204434c4c2d840647bc371478f985a2fb234cc7b5077603f46e887290d32412481a8c5b06925cecc0f878e89af01ac6328b9b09ae31e42a395a328d703b40d183950afe2524455c8d711b6218c438973e84170acc105487382b221cca44420baa0651ac35a86b328b64f3c1e6806b03ae03f46e887290d320ee41a8954d2baa3fd4b7781e3054622ac4aa947320de114c78f820b03fa09a47f256efaa165bbcbd58fe4b02f042439c977ea8d7540c03593cf28b631e42a3946b00d631e4647870f17362fcc0eb80ed1032204440580fd0e525bbca50950aa8d70c5419e946aaf770fe41fa8e13147d5e9639392baae770ac41b6973b06dd30b66168c5eae73050411156ef9faa07947f254e181d650426aeca2b145252ba07ac0a30b56031cb9980f502ea0104b0e491d832e031a3c8c811102a0ac4c1a83128f1f294452985ec8cb70ce4afa87111ab906fe2bf981680d7075c03597a51016606c40594672a06075c03581bf0d8e04acc238b1f15de2c9c07e87290e2603c4c1941bfac2251ba035c80b3036540c40594672dde5eec2a881d700d61b1c0e4827f0cb6121c0df427f90161afc05c85bf018e018c20b827e837f075c0359829306e5ce407681be8cb7611462e44dfb042011406341bf873603f41dd903c82bb179436240e9825a0e04a31406badde075c405961100d6519cc1f406ba83e584419f984b29c203ac0cf810907ca507c18a8545024201ac42f87f7103e22ec17d983d054e0e8c074406b81d6067c08483e506ea507c18a812110be218445d879b116e24744bf806b2a0660f2074d84d17cd01ae32d87150afe51e43e582ed09be057407481590ff61e3c3c88681006a0fac03582fd037e16fc2c68bf0b09b0a4461d583583220dcab77c6c703ae04ac40c880b306a17742f185e90bd61b1405c96ef039217042df80c700c60194328843123e21cbca0287af309a16844508554b09b5ce4076859d30515bbe0eb98350bba1b1c2f186c529f66134405941f03ae5bbcc1a85dd0d8e178c3628b9d01d617042df9429040647c43d7584d83ae60d42ee86c70bc61b14a7d95031016606c40585bf07ca507c2e08d953099613e31c8764b06b540c405981b1016613c095872719221b1cc238c7b0e2a03bcc1a9832b09f202ca339503309d5386c0d94e0b05f1c3c076982eb09f202c09587273036613609586c7308e374407e869930671b1c84786cd3065612e61c829117c9612602280f8b08f199c3545845852630fac21c1ad03620c32c20c6712da55cfeb9f8120b07f2dfc1488b8cb07b2fdc1488c48b07758d43ca83891332))))) (q (q (q (ReplayFast.packedGroup 6 0x278ca574b838dc618c45c14ba3970e01ac0ad828b174655045e44ba380d6056c145880b28ce2bde1cc8af6970f202cc0d96272a9a15dc08686b32baa1adc035815b0512202c5c3941f2ac25b3c1ba8d9517465bf4c13858d033e0f0c5d28d2319ae34ec2da80af021203acad04ba581da54ea5d1d6272a9a202ca0f95611b2a0dd429a806b05125db45d2858d17452e960cf80eb10e52e8ea0f8315184e609c61a8cd0970f0524035815b05160e5c5c38d0901da34241dd872901fa1c4c8244b8780d6056c1458149072e2bde1dd872915ee03f4388904893df0c9c391415b82b604340af89ef2e7e2ea24f7c15b02be04344f79503197127be0ad815f021a202c4f7981b195527be035839d02be04340ad8cb7103a067c405857f01da1c3cc0c94511961056ea8189ef02b604345c38cba97431684aa64b87970e55841ba880b283e0c54c07819f0afe03b4aa696270b1a14d4a6e8cb293df540c0ad96270a6a55342bb956106ea202ca0f8315021a04aca3f95410b1a2e8c5d68ba5174e207438787930f8a267c4c598150e722e84af889ee9747056caa695611016507ca3f96cf2c4e365408686b32baa01ac07586190e221c4c65748ab8b3e55320add503021a056c4558b87aa822eaa455ccbb194a202c1959627303614d4a358cac82b7056c086806b10165534aa0981b0aee16345d68ba3174a2e9c40e81a30726600c38787932c99056e086806b10165534b13853502b51a1e19c88aa82b715dcc0d858d02b6329c6578cb5104a0ce4343415b833e20741ce8c73193e32a4c01812f11b62354438897f170e056a639c81d033e03b43878c3f30323282635c6570dc530fe19c8c3e989f607c42f4c43a7c258b261fc54728d5263e34e898e986b03ac0cf881d0e22605a603c105062521ce3c9857d025e21ca5c3c2492b912c861fc962115c92c067dc82311fa527be35a86b313de27b41dc85ed2baa542c3c8415faa06057a505d7570ec5057e086806b051a1b1c095880b308e057cbb18cbb07ca1a0ca3f810d197601ac4058cad30121ca40778a0b211e4f8c0b58a391e6d057e0af806b051a043414c880b194e16fcc0d94670aee163464f8ca3174632840cf839d01da57dc097981282bf15240af4a398ce20882505c0fd01de423a0afd45b06ea202c086941f062a208c09586c7308e01ac14685bf28fe519c2bb943d1b2a5b3c0af9827141632bc64d980b1759282e341871127761b4c62c415f80d60a3414b8c01180e60bc5c0410d80d604ac35c815f021a282c5ab8295161e202cc0d86b913ae2c82505c10d02be1ae4361806b02560a645ac98312a062d3c2438639308e28e45ad410daa06043234cc5550b711a1e1c880ed0af61a62086c15f0d7201ac095880b0d0e0434bb0981b16411a1e405981b02561ae4405806b02be1a1c5808295067215245c386b91016519c5908a0b159651ac5744b87867230d4614946b28ce2e22580c6b910163464c0d86b91a2e202c40e8ab11a0a1c3c5808b21af2202dc40580c7012e58c42e04b019a0a1524bf68c1b0c7e219c076946717891a1ea818686947b50443b246879016519c405981b025601ac0af8299016e1ae4c23868717923424076983109be1eba343c12b02be1ae4c23806b0d060a641dd8af701fa0e64823415fae7e202cc0d86b902be28f457f8b7b16d61c4c078950300d604acc238686947b540c405981b02be03f451e8b0116da03c45904a3d82be04ac35c984730621ca407e806b147a2e1c078940316052e1ea018b6e947b18e451e415f9016519c0af8b872a061ae45ee80eb025601ac405984717db606c6a68d3d0e2a1a1a5c3c80b28ce2e1a5d8d75b04825d0a5c3c80b3036057c5e080fd2a062c8635c812b308e60c43d7415fae7e51fc35c815f2a0628fa391c81d0e45292e12182411e3928fe095984700d62f44b62868781fa1ca47ea8243211d057e343815f2b2e04ac35c9457308e202c9f1941f30621af4360806b0c725b5451f415f82561ae4a2b984710164f8c1f286bd0d8201ac0af8f372d5e5f32343d5030d0d28fea6096e327b528f6035908b04865f123a9c0eb01de2ec2391c19f0a8e03b438798168d0f04ac35c98470e46202ca0f8315306201ac2a486393036208c07e87290ea61a1c5ea8cd7021237340cf94e08e47202cc13950302561ae403598470e4528e634193b68e471ae4c1882971016606c07e87290e461d4c5c39832946b067ca94492b846242b2479d6052b391e3e408880b0fd611743f64767848608ac7f9411393920c9c53b410d956a0a6457340e98aee1432035c0e900d6048c09580e900d6044c327880b102a0434a40878b0f0e1d9c2f486fd0df61b8caa091ef281e064c0cb80b301ca1cba3b3c6b50d6e1acc51c97412e4628d42f6954d0aa20fe41fa802d147e101caa0858d13d603ec52180ed04ff123482e410d8c9e1ad435b810d0ece2c7cb13827f0ef61044201910f2a061c545944767821a0d0418a96110c9e1adc3b3878f0a8a1adc3279611062a0d0408687670f1e313cb13877b11e6068c09297dd10be24844959503190a5e2c639492baa063152479d54d189631848d395412a0616344998b9118d25354631478f989e31ac62f8c75189a068c29f97b28ecf1ad435b827e821b0d0418a86b50d6e1acc51c9741146a3574b13854501de) (ReplayFast.packedGroup 6 0x303a36bc6d71935544eb9182372a255c8e798823d21695c4e5f48b0506722fd2b7ed3dd046e4f7a9c5c23d04a242b24bbc97727155bbe36b94ecaa63068ca9846d792ee1b5ab3ac0712ce95b2e7be9111046a478a423c04f108d30a60d7825e9803300460a829318515b162ff9164ad5f408c81a84c3205558fe3009284ac6317ec2fa9162ac1717dc2fe860326d14b5e31381dca59f4b3c26d84c526014b3e96b84c7259d57c62629152abab5a1c6d45249a4e6131c26d9248a23f447c7e184c7224d56d624680ed20e12ffe1458bfeab5f49ac11b91b6ab4b18743028654ab4346ec91f823321ad53761bd94dcab3b08d49094cb5836232d2a9dc24f29f932c63838cb0a6db17ec9b65529af96090c7d382412f955386867824f1eb146f68de94e0aa2f08dc86d54f5a1ae46ec11b9280a7e73cdc03553c7a36208dc86451b3a19608dc8d95257a78e4fcc926841924ad4f1e9239253083a49a28ded3c7237a08cc86c54e1a35e490411b90c6a9bb04b464a52cba61e093c88046d9af0e109c21092ca8d8b18e436c411382261b12a4ecf5b24ee434c8dc94118bee4a4aa01c28b0642325a64dc82707b9044e64d8339022532fe097812d197d1b5e41386d6a5874b0c80253f38842109c922411f8346047a9e1c339064627029c5c8270da94d1e41386d512ee53b242dc09710b54a4e11a97bea3eb52ccb9c949ca3e7029423151f18f2a04b45f04cf38f2604bc2be855e98d7204409e8c6b06e52f86c0987c68d8b1b144ed4bbd97c20df41ca8bbc97c32f841bd8cf2a39f182cb6e51a791725bca69bcd372e25422eb898ff3830a0d6278ec7111e3a57d27f0c0ef024d3c762cd87629e03166c8494dcd835e09726aec04f0395219e31c88669a9b0cf49e74d3d8afe53d25c3c541170d34de78088bc9a47162c9f94c4398865542684c04101aa03ea66bc38107062f22439c39b10e5334618a93ce997703ac6454cb9a5ee1d5497d4cb7a5e64ebc3ab93aa996b31ac01744dd81de1c5426e4cb381ae6122658c0e3095d309e1ca87390646309a184c1a3104a0424ba28308995f16742864b5b8db62d6a654c91d062505760ae95170169326e08983231385322e15395a48d8b2ad41908a84842b0c54a0f8b4482bb202ca33821502ba199c8f886c482bb326c10a806500c6202c40a81fd23e25c1c0ae8c8b23de606c0cb961d0b82155418980e31c25326e05a821516b6018c0ad8caf2eb25cecb83866719622d6c05a880b07ca0e7ca368ca9303603f464d4cb186921b12657c25b28b632b61a4820499530ae415b973b017231ae40c8bdd81b6223210ac0b5101631ac10a83e5073e098448e8b32842b202ca33950304292cce40c8bdd166652e210acc6b2eb202d40328265042a0ed2653c1412fc908560ae8b7b102a0984338821506ba1b140fe834927d60c4a651c82707b1135e26b830e966701fc5ee46c596661b14313820499431b3c9e14c9bad92267421088f081bf06c406f872e991717842f386c4990b20941ec4c75a56a0b248a54c73a21a4a4c168933098d7029405a4c37a65e1b349964c2d9fa60b4c8764c2b817211fa613c8252f092bc60d08af0893b12742974bed8c36003a5bacb750a7e15242a28d3696eb5f4c5b6853716e92f76338822697ab181cc184bc18c4a10425d6cd19178a0e246734bab8e261c445b74ba7ac7e26b25d2d7952b692e8e9e68ab5066627225c5c377071a0e3c5df4b8782165b2a5bdc1af04c12d6e302983096672064408880b2e2a60c42e986c495ef45f413491cc947f06841c697492afe055a0aec5df02b9056e40c88111016056a51cc07500e60672461c81904f609f446149b5903228e460f94348ea7037c1af82b680b7016c20a42b38ce2088a0afc07f0339056ea5081e0821b090c8f440b580d604340ad80b502be51bc8fa415f80d604340ad80b502be202c47a98272a0601ac47a812b308e1d4c59c82b316551d4e095984700d623d41468b4316fa0ace39c881d0e22202c1f28375283e0c54035943d0b7e14d42bb8d95212626244bf87cb0462090c86086712fe9057e5bd828d166d02d60ad810d00d604ac40586b50d6602d4596941f2ac25534a8595d50696057c15994af0f221d4c3f38c6a8ea7558430cd54107710ace4de82891369057e4df8289136d02d6035810d02b602d440582b32a9a540cc0d95410b1a057a159cb3705162d620afc15f05162ce45978af116660e2c0d080f110e5057e57b8b5a816b540c159812b021a1accb1395d50aaa550405a415baa06202ca33880b0256056cc23815f00d618645ee80eb17d91866405981b02b6057c51f415baa820acc0ad41d7805a00aca8f94ae82b7540c39480fd0ea61acc35a806b02b60a24086812b03ae5f8c5c58c371856195cab097372b5d075e3a98bc100d6056c145872901fa1acc086806b0256589caea85550c3202d468d87151a0d02d6405941f2ac20ee461686b30d6a1adc40888150326065c05a81d706e52e0eb97910d045a42d23a9d5030ea5278eb9981748ea70acc5c386b300d6056c144810d10162e8ca0f95612a9a589caea96cf1b2a55043a9960b17a91d4e40e96270a6a202ca0f95612a9a36542bb86b32baa0dd418a806b025620441dc87110c322e0c33d87cb133e22fc3a991ef03260dca3a9c1b1054a3e543a995f10562)) (q (ReplayFast.packedGroup 6 0x136c6d5804101725d64472ca3911c9238e01e85d12cc6147c4a388e3121a16d424486cf1c85358e02b85d90bae17bc2d885b309861bc424788452d0e239c1fe941d28ea00c401e8d911ac613ac6ef807908f62392694c6050bde17442d885b31d6e37dc7799663007a147c77284c30de20ff45e7d497091d01ce0398079090110d62da85b10cbe10d2449c1e300cd040e03784368077040c6df88931d4a00ec213842508323c2477b8ebb0c42598c28f8ee9098a2f3c42288e707fa180c6fd48939a5236340818dbf0086224c78685b50b62383c2278ecf0cbe10d46adc8fb1a5f24342444d29820636fc02188931e1a16d42d885b31a52590c9f88f090ba237ec210842b0d96093c75d8ef72cc6147c77480cd121e21145e7849709821734781963b08962574b5b8ece921f16d448784889a53040c6df8d29121e040c6df804311263c342da8e2a9a5312cc2d8884512822f3c77484e71e06347e0a88582979f16c42d980cd0921224e2da85b10c1a116c9f88d8d08ae11342598f031d9e05440378583086e4ffc49d410391263a940818ecf1a52213c5e78f0d08b636340378e511bf6090401a808a979f224c7528bcf1e1218240818ecf00924fc42da85b10cbe10d447f88451a5224ec02485b3096614042778f031dd2160c24881492eed2f3e5e78d1e9a5316d42d893ff086a10dc32f806f1e1a116c6c64d1f91263a94024842b27e213ec77b4bcf82063b3c4498ea50b6a16c43068dfb1e1a197c21a93ff12ba5d8c728410391263a94225810296c7036401741039cd6356c694843f1e1a3c0c4498ea5009216ec9f48f090d9616ec29a945d01ce20042da8183031a1fe4081954d28ce33ec5b188331a5e0ce4bbf4103a98603ec06a85710206201c40886df179e347c2bf8d309a5316ec4498ea5089e39ac6ad8f0d009216d42d893e91e121b2c73c8d292a825b04be54e7991263a9422797589cd7356c7868e0f11263a9427d8ef71ab63c342278d8d1cd6224c75280490b6a544c0f18dfb1cb6221c48884889cd7107c75d4e2b8912383e3678e509ab7224c2268ea4912739444498d8d1bf6090401e86030b6a109c21284191e123bdc75d96a30c42598c0f1851f03723ba4443885711d2244404583fd091201bc25e86cf1d9e3c0c2288f0c912739446ad84271e12109420c8ef71d765a8c1fa80572f0618849e296630402080c05c97571c1e224c73c843111f250140ce8e2b0e5e037c1348a5505e239aa69bc5af1a6d10ee32f843a9b3b180c6ce583d87921d0c40d58178d725e1297fc54925fd01860309816b06f192432185eca02b01640f04fc39f860b9c1689014b02f18b420a55cd8e9214c2870c3652b993f0e7e182d321c10a0e35c940b302e0a0ac1ac5db0ba6195ac19c701057160be7dd82d32185607ec0f8acf0e262bb2c0fc7150e222b320ffc1ff281502ee00e80bb03be502ac0cc7030dfe206ac0bc0bb0449604ea86945ca7c320743ca955127c21f12c07c7952aa24f84a4446f78df21bdc40d580b8f3e0dcac04c831041909d605782749ce739cc0ce58038c0a194234fc69f0dc51cf639f873d0bd960061ba945aaff71cdc2a08764afeb167c2dc57f39cce506472957ed8d6e5f9641b86e69b4f042c2a08da6afbb536464d57d98aa6167cb7356fd8a52017c20b51738e8214c20fac32b135d07beb7e917303ea07bc848466b8cd611225e0c41117825f4e314881aaf9b5c5432857cbac5e11242e9866b27e211a2b0ac83b2c2958be232969f08c14646b17802f23220154143518783ca07c48c34a0b8c72282c36257c990a637f2362c8230d89416e82d9076af8b0fdc1f985e50bae1aa422f57bf8df612a2bd9c5dd0ca15ec6a758728af571784bd5579d8e6e14f4bc4579b8bba016abc5c5d10bb61aa2b7ed2312dfa4312b45ce372d163922618c6390c7a30c269bc3af0d4e1fc20bfc38f10425934afa417d82fe05f469b4ff391ae234c45f88c71fe60beaaeec1172ada506cba297d884c7021c13154eda43a48ea451c811100e1b920c3c28b06f2082441386af114609cc0c081872bb9228e451886d1192234c1ad817d29d922a64b88475121622a2bc3c8330b815e16327976d90621b9abb4c6210ca95d8e32f82431c015d8630e96a0a9cf05440aa8ffa9ebf539c7af505ba09e107482d53df87ea4f7a865d0d7219e108486552e386fa2f7a8ddcf5f046a46ea36cd7870db24b4c20c92e2aeb730141498c1ca7bb3cdc9ee56318c0658c29b6c67b26d93e561938f94aa5b1ac4a964e5b8bfa396ababc74d30015d1631697c8894f04442535173a2e6079c86b5743807e2472ad2c6db2b495bf60f4916aa7bf18942f64017802e007c03353dda7ba5bf49ef82351ec1544e02b8066a71718743048654a40f544c9038fa7046a452256ecad315ba1234565423b84764e2aaced1632b3a3eca9c5d3791e5208dc7a15379849e4e2a99ed379267a108c9a953798852106c9bc516fadea45bab9fc0190042019ab9cc0572e0d5cde20d8429084a4de225bc4bb09a6134425b9080a64310642139320abe3189423c975ca5af015496b52c3832215c2939d2732be23f52939c4c309b63f2a924d249258649ca655c28f053632aa8b7d0cf24d207a48b75207aa26481ab97c62703b525de4bb8c9aae472c3c5848293160d303e6048bf90526) (q (ReplayFast.packedGroup 6 0x23c6ba8d290d9616d46ad8434811f10f42008893095a00ec02384271baa109c02b82e71b4213dc0478584887b1004256824d0bdd100625684b1008e00ec200843d09c63b846d98dee887b243c2584401849a10f401d80470d9616d420044b1912612b401d8047084e1b2c2f98d531d322f4c3dc8e951bd612c47474893912612b401d8047084e09342108e8b1d622f4c6ed8402912712b4213824d08423a2c2f7c4f3080512b601d8047084e12b447288930bde2f4c2158ede91cb10ac74b4893895a011c126803b08563b7c201844b09663b0c47193f9086917be2158eec895b10ac01d8047084e3a5c365824d0b6a100c25984e71dda10064728d2f1279011e0238401084e3a82200c047007617bc256845d08aa109c74c84211d16224c2008e950a3e5994ac0862528c1224e25984bf0b0b161474a44ad808e12b42138d751d1e040c44989029233108474544ad884e00ec02385ef095a35d42108e8b1aa612c474a88e31236224e44489191ba912c628f96652b02177421f847b01c212c2256c451084e3a6426c84bf1b423a542108e8b095a1774b3245ef808e10ac2138e96808f093401d85b10856011c22d8457089a17bc6bf8eed1d86040c47f88451282100c259858311c6054476f84ef1b5d17be126843d049a00ec20185b109f6138c2f7891711c635ec7708ebf1b56040c0a888ff1282160a2f7c5b50b6216cc47e893f0bde36046bc8d5f0b0610dc038815300d235a46b882572bae5acc8e994f70a9a34922f7c93f11fa16c40818ec51a3e3692023c42b007616c477985ef008e362444981031d9a112c77f890f09f6138c6dd8ee502a23b44471490f849a100a449c5ef08563bcc126803b11fe211447196811dc9011e023842b1de600ec12693f109f636ec1738df68bdf093421ec4b3080501c62da85b100e2199421e45859aa6599428f85dd2b0212a4a4d813f01ba5bda200cdd511c6246c4448919179e35d2126c03b0ba2224c304860d049a3c14210842b1d6e3bccb328ee50c1a37dc3048f0507fe100477f845908963624766810312062224b5c8e4c880316c425f88e3122e24fc2c182e7029203f46dd424d8c1216146f9860d0baa174c2f783ff080209342258efb17a63b8c17396511b6d0936764865f086a23fc9ff8845128225741268e83121e3b8c6aa8efb08ca1ee4472940709b208a411b8db71c4a52a4a7b96e29aab355c6aa490f8b6216cc3788bd311c6125c77d84c701925a4c6db45858bde16c42d9842108561b2c2c28d630de210045e983ff1aee3b146ef8ea908b235e412782e7121e369442296a3092e078c06480fb02925ed26bbc4351bd623fc422871511c5358e36585d30bde17446b18d911bf610d46f593ff0f7225746df944308b235dcb328d7e9bf73b0cb328ea89bd7197c21a93f70d0936fe7588dbf2cc536463658ebf1d5a197c21a975d27fe474c4ae944328821a146bd8229046e1ee422c96d31c41161621584211b2216126edc4e31d5916162e88d630baa0ffc22585849ac7376c6f596651bcd16166b1975d087e16126b1ceaf1ac63ab22c2d6631b7e161476f94a905ce36ba2c2c7b90d9616c428f890f12821614173814901fa36aa6dfcee10a3e3bb26c8c6cb084217642eb85d10b6216cc378840117a6112c75880572eba243c22188451b2200ba6d9c42b17a60b9c77684fb1b65368e3a087849b23032424b4d5585ce35526abc2e705c636dc0b78e829aab530c6db4919ad7238e2126c24d123134a62298e8e99671984a7e4bcf85c60b9c1688e7d1b4239644a3c16b1965224e449803a820716d42d8810291cb16c46aa48e38b6216cc378848e912717642eb85ef0ba216c42d9889311c6109c21284191ab23bbc759975d278a015cb31851f1dc6130c378848f108a239c05c83fd283a00c401b8db711ca3612471c8931d3a1084745842b1d2e1744b31851f1d2a1bc4bae8057278a16d405c88e31c721b4c4a38d2f1229251e2d885b3092e123c06480cd096657ec6d048e39aa617642eb819d2aea01046948da0912718144718ea1128e3a2c20f8e971126221c48885b5179e1222449c6051d4237546a985d51aae35d41738da105c60b444498e7d1cb2014cbf896fe9aaf18147508dd51aa617642eb85d5007e0b9c6d08d911d322f4c74a84e501b2530ca4d81610a4628e4ac84bd38b6216cc37884bf1aae2f4c2474d9182da50a26abc5b10f7212fc2c0494791c637544a388e31aae3a5437886051d4237546a985d90bae16c42d9978300ae01040478d75012e00bc0648497122e23f421a8e8f08f650126c6c079005d023e02086f10b6216cc1278035112621fc443891310ae123c24b84b3001a0324a16808e9aaf18144718ea11baa354c2ec85d70ba25bf402b8d571b42010406c802f00d228e46ba824f006a3834449c0411126396a6abc8e31a530b9c6ea4bcf8d9e38e24a3c2e71b41238e2ec85d70baa17bc2e88425083234a44718eaf1aae37acbc18057007a251c76f96fd179e0ff4a0e84b309aa36bca548eed008203642b39423005d2f3e02b85d90bae23849ff84351d860b9c6d7804101b2110c01749478b6216cc4a348e38b6216cc4718ddb007a358c756894789861bc45e789469ac70b9c6d184e52cb535563dc858091c717642eb85d12f06598c9e280570a3e358c6aa8de711c6) (ReplayFast.packedGroup 6 0x2f640768da082cb12cc74e8ee3098a36dc02094673041040e1fb807106d21704259803b0aea040c257851f0056120c591860702c9040e01d84b300e20da42ba810286d31afc2078482820717042a883690906103c081436980761adc23c8bd502cb239421389188207040c2e084830a4a0f2440d84b30aa200ec2df87cf0e51040e2e0855102ca17042418525084e354c40d86730c62149c03884b3007616c42df88932d1a1f3c36f8ea10f561b2caf7836916ee351c5ec8cdd1a92040c39141658b8212cc038855100760594b2e8e9c82cb170424184b300e2154401d84352cba3b8c26284bd1b6e3bec0208893280a059407d44359ab216fc30386512d1a5032038c5c100e2154401d8435094e18cc37b44a78b6200ec2f585e90d6e11e45ea8d47094e16fc221844b0e5e30c447244358ff206340c185b1100200ec37e85350e1610d431986f70d6e11e45ea85bf02065dfc5bb863908962392081c333020518ce1e283c92cc22d146a8443581de16c4a3380f115f9040e18a870d063a2d02038c5c123a6120435b803b0baa5d8438986eb0b62040c56c8adb0aa2351c21386370c6601c4b278e8f0cbe556c21a407180761754bb08713084e01c4477471380761bec37e86eb0e2501c601d85d52ec2040c2d88d470df61bf437584270c7e593c6178e5902ba01c2081c03b0df61bf437587130d96109c36988ef2c9e3964038c0710b6216cc7478e951aea034424b93f9020501c62d885b30f4a116c7478e951c36034424b93f900e123beb278ea08f4b576472647138b6216cc7648e651dc6034424b891711fa10d403881031e0a3894aec8d848aeb0fdc30793f100321c4a295c03b0c1e181c03ec07d1d2e10ac74e407d884e1094777403b80fa00ec126c58d0b7504fe09f802e811f023c74b84191d5d023e20f84251d15011e0c9847b0ae900ee03e85b10b66023c01d97871a8500ee2d985b116b6023c6a2807d287a342c3d2804700761c3c69a859d0a162dc4073890e811f2f3c03e87a50a5e170441b880b2f0e16ec0cb852b16b6093401d859d011e103c2408651089623ba5e7c07d10121702487c3390a92243a5adc07d105a168c2dc4a3d905a5fd23d2c07d0f4a24f62ce85ba91df01f402388ee8f4b1e9403e8047049a00ec2e096272a06202c40688330b76038404784af28c21774225865111df3bbc2128e9c8f4b01f401d85bb2f0e1704416859d0172023e2da85b1011e3472389c4410bd9187623e847f102a065c299461388fa11fc408959a8b2f0514a9544e18b2e15b203ec07d09c21616419945080fb13842a9807d007616c42d98d350b0a168c38a8d4489c301f401d84e10b1a16c42d98d430b3a168c69a870f1a89138603e85852dd6517403e8535008e16d42d98d2709c233da03ec07d0a6a011c126803b0b6a15342a887a52a0618743898613127a23bc5e9493d947a11f2389c61d007601f42a887a52a061634a30808e8c3b00ec126804700fa15342a887a52a0616c440594670c3a184c2c6808f0e262de45ed80ed1b6e02e426f408f8b6a16c4047461d8b6a16c4c188b5b0c3a1b1c35b86b90cae057471f8e4d0bf237ac38787b91a56163472348e78b1e16fa3d2c8e70aa2153401d85b10b1a168c69c87111a751e863d087a50bd9239e2a8854d008e16d4a2e88e7127a5bb4690493d808e14d42a6855128ba239c2da96ed12791d1635b848080fb16d42d98bcf0e8a10fc023807d27de349ca2e8cf70a6a13862708b5e979f1d1421f803b0b6a2f3c2a685512a0634845e9c7151a652f3e3a2843f00fa14d402385b50a9a5174477893d99ea13845ae48efaa065174023803b0b6a1c3c47784e119fd23be2da950316c91d1603e80470b0a1d14a2e88ef11ce09342da85b10e2634ac49e8a3d881e5534328493daa9a60c447147138e2600ea487c801030606343fc8a3c91cf153429a85b111cd23be03e858528ba15343a28535008e093401d85b10c26239e69c8b6909c2340a472ceb308323a72471c0b909051d1603e85510b09184e77d84d509b23a74b248db68bff606425445858b6616c4a2e8d0b0a6a011c9f78d4316e2138619c84e080fb16d42d885b300fa114c2c697591a491006a2f8d0a80fb112c03e84511d42114c6ba8401008e3a7412685b50b66154432886590c26188431181e31d163814027840d11de37544448e5a880301f4023844b1d3a1634200824d0aa2161432b85ff0d72057471c45ff8b6e564a2c2c6210c8a57e4a04844880fb16342008047049a01f40c980810892154420c85850906238c75945858b6200ec2c6854d0aa2100403e80810b4a11442248535008e093428f840f0bfe1d145b48d390b0a138432883392bd2340a2ffc4db098634246d544e19002060c0c687f9282501f62c68401007616d42d885ff09c2148c47284491a3a005403e85a509b6530c6a7819c91cb17fc28f88e50336206424148e58bfe148cb7b45ff8e8a17fa471c6b73061224e293847b03391d162d294288bff00ec2ff84530e8a130c471884511ce50741fe80371abd1d1601d8dab05ce379a2f7c5b50b62153468e4585808e00ec7718db70986238c4228d8a896302e4a4344ad803200ac07d4445802a5b0221ec61f0e8a17b2200c445007616d42d884410a9a15442d18d1d011f34ac3878d2c808f10f42008047084e)))) (q (q (ReplayFast.packedGroup 6 0x4f247298e8908d65e0a2f7ce370c2a07946e94575868e38dc30a8819101a0f241e28575051e0a440de86e5199516b62fe8de11cb515d61a98d7307960f1cb3b8e8d057e08a41a38e9f1ba614ae72d80351db10d4e6e988eb0a5639ea15fc347078e0afca458e0b08c50afe1a38e9f1c6e0f1c1e483cb1c3213341188c3b18720afcadd8574857f0d4c73d83c9079630e41e38c3b1b3e0afc2bac2a71cad0afe40983c7101a0f241e583c5057e3ad47498ea307660ec426387e90b5a31021a9c3cb078e30ec1e28c3d102620341ba837d06a6312472b8eb50fd50d1e71b83c707960f141a385751b823864266822d187a0ddc61d45c3804a005407c45759ba60d1c1e383cb0aea38643368227004a370c1e383c9056d15d66e98375040e0974295c0871b8d0d1e71b8e7b0abe133470c861507920f2c1e283470a56374c0f2822b17c630f461c82031cda0c8458a452b84b614ac6b943479c6e39ec74d83470452096c6b98dd3006a5ae444388570d4e35ccb3c83c7078a5af41da43479cf6374c1a38ea31cba0f1c1e495bb2d09157e12b8dc08a57021c6b3451b9032066c24044cd8c2a09a470c44a790621b92207c77729c51026101941e8803539c78881531ea90da60d3884686af0804b6842e990420cb44a488d72d5a2352126c6f109290636036818d0b8a170c44c820e831b06e40c4887f0b9225541074189881206e20becb0f01d62e22098c31d054e1ce43ca881d0e22062445a898713325bcc17490930ebe1f143e184cd0be205f4465961706b20d5c09882370c7e00e40dc888710ba1524079417d8e221e5440e82a7063a06244cc87c50aee1ce44c3875f116a424c29a82e91fe605f44a482ef0ea222fc17c8f9503d206340dd86312dce32b20c6d6e7161105f618e82a702f9062645d88c72115060e153961701e2469c46541658af226120a1c7f70fea123428d855f024324c44914103989e048203ec7210e3617b2038c0a102f1011ea5786e6807716cc3fc818d030606242d885b50ffa200401d870b008e01c429a81431a4a17bc2a88b611a5605945e6807d062a0ce467c945d0206517c3f28d2c82cb16d40a180470b6201c42d98d250aa21534bd8803a82870934a81858d00e21544a2e814302c909362c6945d028601c429a80470b6a06343fc85b319ee1554419946716be608c5e5414380e214d4023803b0e1620042da8183031a1fe42d9854d0aa6349c67b857516bd01c6126803b00e2011c3fe85b50b6206240c187f90b7613fc68e943d19f21c2c2d185a51a5a2f342538b60827f050c09f408f807e363203ec0ed0a8e5dfa038c04700fa5e0c0474047880214ac0388369008e00ecad487d90b261cb2200c36900e200ec3b995a90fb251a21b4c071007616c431b875106d20c5441b883b081e1a6420087a50c6601f4bab82010cb11a662a68400881f01c441686370ea205921b4c63700e2200c2d881830b6620dc41d840f1a1635041b4863912ee02e414c94f118fd103e34c8071105a20dc31b8751008e00ec38987250a9a1e94047807d081e19423d2c54d0e4713fc2dd471380761c2c40085b1030606343fc852b0a6a5d9c5bb469980e220ec41686370ea2011c01d870b100216c40c1818d0ff21a6429a854d0ec21c944c9860b0c0e2374389976716a91c4e0c187f906d20f743698f0486d300ec385880103061fe436586cf06d11a66038882d0c6e1d440238699007518de038883b0c6e16c44198d1306562de231bc0710c6e16c42d988331a8518de03885b110662de4689804700e200ec419882d0c6e1a66295893d0e4918de03888330b6220b46a58047007614d42db854d0c6e1c94a35860f0c165e345ed46338c660ce41918b408c672d541938cc8808f01c44168833007618cc38586fd008e20ec29a86990a9a1ca234cc8010b62060c3fc85b31a8a342c6a18713080235b2319c071106e20cc02386330d311c4e2d885b306ea0e541be8bd727aa33ba36fc7c52a7a321234cc5b30b6217542ee8b710b6616c46a08d430ca2152431c8eee8c6701c441b883300761bec2ea85dd101620242978651032e16ec240844b00f9011e01d86fb00e2202c403843f08fa011c24040718c66167434c80710b6216ccb768d348d3318cc01d869909ea170234cc5c10c6601c401d85512dda18dc90683e48c6f16c42a88d3916d214d401d870b1002060c0c687f90aea340a319c6330b7215442a6853528ba01c401d870b100216c40c1818d0ff25bb46818b690aea34e2319c5b90a6a5174038803b0e1620042d88183031a1fe42d996ed1a162dc469a85531a8615d619c9766880316c42d98d0b06722dc2038c40100e21d4425986990b4615d22cdc32328c515d601d84b308021d44394410381da040cbbf8375062a517a26fc1450f520dba200d6ed0801129e1ca8102886b1884b31440180e216c42d98d430b8216c403885b316e200ec38587fd0312060c3fc877b28ce540c5eb8d4502060dd41ca840080e302e4038436987ba166c3af41658e5200ea038d6ed00e1040e2bf959f1a7901c61b485c1096600ec2d880710206120423f86bb0d6e0fd428f8551086a059456f8b791a8e4f7c305845f28ce118c2d191f3013e60845ed8d4b191203b43418dba886b183c9f880190bd9059601d855117aa12cc2d88165084e18e45bb946709be) (q (ReplayFast.packedGroup 6 0xf04084887483f32084097857d1929062e1a7831082631fec1ac405da79e04c40fc8b1f2de22dbc02e8b6d121e2be419e8b3f07360bf2098c13100ba2db40fc8b1f2de22dbc40e8409161a062c5b588392ac2507c1ba839f062a1c441a58b4b0f2a52244cf898b0c7e1d7c3b187310e6e14d4aee8b6683174f3c18a8b0d02622cbc148805d16da18ec35781f9163e5bc45b7881d0812243c57c8bab07361ca41a592431ca20e7c5a58795307652243988737133e2d9c4c595dd0a6a1d8a098c05d16da07e458f96f116de2074204818b040e243c57c80b7299a533ca6087f32a3a1c445ae8b6b0d56202c5a5839b0b6a507c3ca81313076239418a9489167e1cdc586899f16ce18ec4c587630a6a0184ab641f980ba2db40c58207121e0f1411481f9016e533ca6087f301fa2dac40580b5283e094c586834b036618ec17f8fbb21ae430c446827585a6436a129c1f90316081c05b87f31016507c0fe94c083f307e4a2a890f15f20e5c59781f92ac22dac146805d16da1ca45d5924283f3062c5978209169601745b683a316de1ca4388840904a62b64a8b83a316de102402e872916da1c4493f818b03f24a12129cb6f16d61a0c146928524fe07e622e8f63046a436a0edd78b282d0176b088b0d0316081c1e2805d16de5bc458f81b303f22dac14b81db016e5304a109455050a2cfc1d1801f04a60adc86141dbac222c3402e8b6f2de22c7c0d9890f15f20e5c0c58207165e08245a583a3291e52cc1f1813d067e0aec59f85dd037a076c84b41f9ade22c7c0c582072ac2533c1d18b2f04122d2a02ec83500ba2c7c1f2839f28422d2c59f82a7121e2be41cd812d0f2a0d644638999163e10240c58207014a07e45b5881f293e58b20fcc0a50d42098202ed611161a20d40c58207036601745b5941f299e2b64a108315165e2cfc0de950916ba09d40fc88a480bb584458681b30316081c1e2960d062a0cfc59f805d05f22cbc05b94c100aa0a1217cc1bd0ffd017659f8315161a0a5c341881f121e2be41cd84090316081c1e2962d0f8e57245a587fb0f1a2da40a28373054a20fc02e8597165e06f417c88c1114e09d421f8b5c8fff0a5c4cf81f9912a07e20c5c18b2842540c5b687292a062dbc38893cf11362c7c3ff8b2f03160cf458682892b79226e44d83752a062dbc204818b121e2be41cf94211696603c5b6489b8ffe2cbca818b6f0316243c57c956116d65084a2f8b6d067a1ca43888b0d07360a4492147ffaa062dbc204818b121e2be4acb942107362db4394871127c22d2ca8e8b0d163e06cc20488ef16d654348b042738d5602d41394253905e0a9c1298b4a8317062ca818b6e84a70e8c1f2418b921e2be41cd8253163e2cfc4878af90ffe20d4b0883e5283e2c341cf83151696554415388cb119a22fc453818b014a516459747ff84a62c7c59f8b6d05fb09dc0988b4a84ef0e7ca2d4253881209dc5b5881f167e243c57c83c5139a273c114839d0d06094c14b828d161a2cbcb0880b716da02d439c831d116a1c441438b4b03761f2c4cf88bf05fa329c4a444099076537a129cb3f04ee2dac3ff8b0d0d06243c57c839d103e0c640d98253113a226c44f88bf10da231c4d095511696102441a94df0f8e1fec4b08b2f07ca243c57c839d103e1a0c41a94df2b922da4a0f80fd161a06cc11487ad078a2464ae0805d06ba60ba48ccb0d121e2be41ce88ef2c061decbd147ff921e2be41ce87ad2c222db420480fd0e521c4445a9243201e46fc5a582cf06ba487a204cb6d0f5a1c4439490da84ef1eb4487956104ee2c7c20487ff2c220ee407e8b6d0e521c4480791bf06ba487c16790da8fff09dc58f8b0d03662c3413b8b1f081220e459f8adb165e06f484882f7ae5e524437342779072507c18a956106ea2cfc4878af9073e2d2caa88131054e232c4668b6d117e229cb088b0d1232062e0de82f705f2062c3ff827688132b6435c840915b71ae405b8287107252d43734ad99072507c18a956106ea2cbc1448b0d2c2205745b687112a9a170437286e70aee14d433d863118b1102641c84090dcd2526082819c921f243c5b6883528cd017605b94c10fe60674360805c9233604c597490fac2a2c7c3a8945716de1ca4388839912322cfc45a8b4b074255845b59243051a243a48cd3cf2c2a2c7ca2b8b6f0e221d44394833d161a06cc86d8289121f531459748ef852e436a472d597167e22d61c181309133087c449c07b02bd2236408880b2e2a4fea2b2c5650951211e96796ae908732c47094803902a4b5c18848018c9e1b8a3fed31b262e108498a4477890e1ab423b47eb8c8e19342f647d9901e0dba3e7c84303391e96230866b08d11c862f085d90ca11c6e341953e8e273f0c94f82cf20b11a6630185f725a518de2fa96c48c67176c2e986528bdf176c2e986508aeb16942dd44cd8d72206a1a9c64f10620d043c5410f8792043c44683478e860c3a15fc575057e162472b8e3706a613341a38e9f078e206440683c907963a6c37086cd193a0a9c64b45758bde38dc1a984cd078e0f2c31982030aea2fea319cdd3057e162472b82c31cd915d61a982bf0b12395c71b84cd07920f2c1538bf8857f0d4c15f83472b310d4e6e98e3706a635cc2f7857507960f1cb3b8e8d068e3a7c32f82bf0452185472d85ad10fe1b3444593ff1d36) (ReplayFast.packedGroup 6 0xfd41fc87390e6e29dc7098aa89a1305ac28641bf81e21c540df4d0381f214223cec7410aa25e52270c3f707f21e742704cff8b3233c2061c6c30185121654687930b2e2ab2061c3f507ee030c24244678152119a67bc6b708f933c609d95b8995732ac5004cef87ea0fdc35586ad090a2aea655c0a319553376aa08cc981525f12659c3f507f204240858cad94f6384c5634cab805a006c07f817a947b153451e4c97a9b64442619c057142930be97d914b05aa4cc2607d5952b6e5602023c04700ae30bc6074c31ad922674213871285970b2c171855e85970b2c7ea82cd1f790b2e16582e521dd30be61880608fbb56dcb8382868fa71f743e9881a9837095c1dd4c0fab6e5c1c4604c058b1a12ba5fec6e50dce1884a5b48bb874a4652217c6290e9a598a023c057142a5d642178057082a18a42ee85d12b0230bc05a973f002e325cba283f5008e2f5c1e2883b28b64f3c40d834b11360d8415e442f80ae5cfc00b8a15192e30bcba2840507ea22ec5fe8cab2eb2560420a834f0ba21774bab8c11008e5c8c6198549181e3014609842f1835011e41b8046980b042439c81a3104a54ccbb3870b05764a425fecc2f2e8a2ff2217c639090e10bca9648bb985e5d1445d8bfd878a005c02b8a151076516c9e79759073e5604b83834b2df2226a45dc057142a30bcba28cab180a2c1c5fe9759104a152419c81a32b020d3cbab8bf90e720424bb381252a66217c45d82cd1f2932ae64b8c2f2e8a0d3c48c4c9f851a2e0264ed351275e136c8394c33aeb630ca64bcc2f0cb218845ed8657106e4f9a644c081089131fe31487412cc5252633a8365044d246648c90a51291316602b95fc989f17342474961989e07944b04c4f9e7607cc7904c378c42227cb314c2f985e30c602b8a152eb130bebc38bfb8aa256025edc6b72e711c4e7e18712943f287c50b829314352f66333866910352f5e0e480b511811576468855c97ab1a9434b85ec97a709e4ab996b2979f520c2f6866d0fe52f365e880f115fd2f2eaba819d018e024c9f54bbb8b7611740634bad8cce19b4a744baba22209047be4b89975a2de65bc8bbb072a33c25bcc37b25c52dc62e9968896db43841ef881a96d31cec08593892a492d5e44d80e32835083e107831b16ad2d8e890914d098a3f3256fc11115bd12763a0849c96b7582cb1891250be2448a38ec7190e3a17b2462cb5b0da623125add3530d9e4da25abc31716ad2d461cd8cea9697487461b420f96860cac6654009846209a433096fb0012083a5a0cb4103da07cc8534b41a2c607948d54b2f8e860c4a56fc7410a5d2b6e6558c9f0522341256cc831008d2736143940b0256611a4d0c5032d9d239633688e492e7095caeb496d92da42640f6912292db07cc0f2919292c307b479a4949923242540f69100923307cc8c3490f84ca01dc12f47d981aa1f6202ec05d16a123be40488150dcd2396b59822100f60a1a465c66d04b21aa2460c0b7050d1d1605c8744914b19b412c96e2913f20ccbe347c18d3a20aca5f46d58f8225b436a489d86ea227411f9750913b25cc86c824b1ec1226e3a6976a911b487c167900e8e271c4c893483f8c921cf23ffc5dd0baa19423afc0550402019a346c2d105c60b9c809455f8abe0b3c17092968abf4124164901e89e3073414344318e6e14f4c2743eb8afa569a154c3212add070e9d5820325e500160e18ef11bd20aa473f80051afa23ac70f86151da63914155c2370bfa079413486cf2fed001672281c31de237a41278035000a18541e383cb03ca396c43f888712aa215c2188e1f2cee592c76041c3901a070c2de4005855239fc1e383c502920ed41d880050d4e3bc2002c3c5055239fc1e38149076208a41da87ad0c2a0aac6f485fd07d635f44758e1f1c8a09a40f2800487d737a42fe83eb078a0f1c1548e7f02920ed41558eeb076208a43d68199033606541e481510d1a36b44b395bb1112397c72d82c31c0e39ca1f5c3c5055239fc1e38149076a1f941f5443184d25c0a155c3c70796198432f8e1f2cee3b02154c2ab055236b41658eb51cbd10265c58cd717710aae1548dad05ca3bd20e1c1c308ae0afa154cde9078e0f24add82c91cbd070e0e18ef107f60aa42048d7d05560702204c1c31de20aa42af8e1f07d61f8c6f4803d0c2a0f1c1e28235076a052472297c91b390aa66f482a91cbe0b2473f43eb88123bd2155c3c7078a096c70142a9878e0f2475a8ef505ce56ec6d641c3878e0f242048ef5038637fc72f41c39bd2070c04383fb038210c470f8237007a17ec0cc83c7033606541e282c9058639fc739816b076a381c3d68cb30371070e2188e1f0cc217ec1f586151afa00dc11e806d055205246fe81c3109d0aa62188e1f1afa37a41648e7f00da08f401b86610bf60fac30a84f1038725547279703034e0aac154887b038620f2278c3c7078a25746b087ad076910c62188e7f059237a2218c3cb078e59dc2048ef50cf60fec475843109e21f94233443187960f1cb3b88eb086206542b9c5a502e913c61e383c5076910c676084091dea204c0ca8d9b0ae63bac2788edd0ab212f4aea44099bd20f1c1e482e705a236b4add8e5e87c71d1c40d42fd8bba175432b42f9816e031c41b954d08ba1b9215bd40501fd01e603c94611016206435f84310b810a160208b6284a7))) (q (ReplayFast.packedGroup 6 0x273a152c8b3054a167447089ce854b14d468e859d11c20a924fdcacd0b422832470c5450a6a34742a189da9167167456385e90bae17942ef854513a11bd61ca95cb2afe57d2284c5a51419141e2d289b28a0706840978158899b1e4c41087c4842301bc11a866504210ff69e7827e8593150456642a58a922b320dbc113036e092c1198f4c836f044c7998239217106d686981b51e9a09048dc41b5845608d47ad40d181a2044c2f485d707e60fd415281b5059206dc16782d1099a0ff42818a5d0fca414c816905f0e4e1de48424503805a006c37a908687fb0a9416783fd07e60fdc1fc90530a1241b483e90830ab212f455a43fd82260a940da82c9036e0b3c16884cd005a006c1fc80f902d6140c1fe8fab048249ba281c01b005a03e40b5811307ee3e6c120925c87fb006c01680f902260a940da82c9036e0b3c16884cd02d60fcc1fe8f890482492a1fec113054a06d416481b7059e0b44266801b005a03e40b580ff09660ff44708913129a3eb41209274899b00b41f9801b07ee0fe498c9333266e4c9482080ff0966140c99a8db112990a961528113005a0fcc00d83f707f2448489d914d099a44441cb8399059a406cb33915b22aa140c07f44cd81a243f4016801b099a141c8ad82d31f9a1bd60b780f88a0f0fd41f991210bd2175c3f287270ef22ac2266ca8d07f245341fb913b07e6448408982290bd2175c01485e5000a45544fd894d156a245cb43850711fa4564b2f946d0fc642e43b587750d5225cc87084cc81a3044c11480290bca0fcc1fb83f9058e0b0416282c322223f34890913b229a456c54680d10dea29748aa89fb129a246c48b9687116623f48ac965f217225cc1128d2d06a20c5c1564a5d8a0629da4e4c7430619214e6968a6287c304e41b54113954a044c69583e107ea106421392df04064e121f0c3f526ea10740e14113954a2aa4011801b07ea019c0f189c9022644bc301803d126a221c42b88e907c2399c7c843e187f20fd49bf802d07fa12cc262965920bd044e00d802300ce31b410081e3062a2a9401485e50832214c9328fa1233a450c027861b0c0600f449a818910fe099c134888b2402246411182ef04aa517c99483e10225214e55284191392006c011806718da080401b806f24ca46748a1808b10a636724e4c31507ee497452e8375139131b655283f307ea31b420c95aa98db2a941fa83f3270a109cad54b63ab5610642139384956344bc20e915694bb2a9455483f722764c94301803d03e206e444388e907fa12cc53b8a5c954b0fcc8908aa9154a2ac49b282c9059e4c644d0905295630fcc55282d122412a961f9912115524a74558936505ce414c171931902de2a92558c3f315522ac482991210bd200b401185d700360aec5b196dd05b64b441a0806696c70fcc8908aa90fca0b8498c4ab18bd200b42eb801b0a065b1c3964aad8c063af2554c3f307ea2aa4890912f0832450a554caa9005a008c1f9801b07ee0fe403381e3155a4d249ac855915622ad428480f9029233c452180a11f125ed404685c5109e2ae69ff8678956b0fdc1fc8ac90ada201c2de4ab187f20fcc9ac802d003612cc26080ff20a52726a2f89c8955b006c011806703c60fd41fc8603007a06e444388e907fa12f49bf841927452aa61f983f526c24e0c20c93a8954f0fcc1fc85ab0a0d2a961f9801b253a5aec8294a8d805a0fcc00d83f9096652945b1810102de455253bc02d00365a4a52ec3f707f24e5c262906c831b00d40c64a338cbe090c2fe8de1037127ee1fb83f9227615648a643e186ea0f3c13f883507c127261e7827e92a30af4109954e86a71d0c1a949358c0606e248cc61b1ab924261f983f909a64d94464d087098a4ef243aca891c262b5a0f7c91903dd09fe13f9503157112de29a84b684ff09fc4fd87ad090b0fcc1fb85a519ba118213fc4851a5a29741e183f307ee09fc55a8d13103a2a9c43a83891212252c4a889991192554c51980a523e6118433d85770f8d24262d885b5155a5bb4552487590ea067c4e44875890a0fe41fb8a8d0b2e2ab4097827f156a20746898d2d14ba0f0c55385b1100a242443a8a77126a2aa253bc3f507f2384c53b8109139112161fb83f90f2a1212553cd2d14ba0fd41fb86ab0d6211f4552493582162722484cd2d14ba0fd41fb80af18562a9213fc1491a5a29741fa83f704fe2ac43ce8aa91a722a9c2bf8d3b155a535449a8909185631b45524d3b829234e4553879d155200b400d83f52dda163455289c901f603b420390609a73154c2ce8d2084ff272467b8aa5029200b400d83f507f25534b1381230b1a154455380fb155a2aa4076840704fd33de1fa83f719ed34d6052825c9a5b02dc17c94f11a590be635c82f89a5b5314a818d2d077628cc1fb89fb15720e6c0618aa50bae17941fa8ab10d521a0c991932708da4cba697c5e90bae1c9c00d802d01f20fcc1fc8cae93e727dc50888b513e534b6a7993cf1a5e02dc69681fd050d34ce1cd839714a534be05b8d2d050e006cb22499d8e2623c420e899c9a5b1ae42eb8d2b2c2202d4c1883f307ea495a695c01b0046019a4eac68d0abd21de08483c110ee572a4e2c9d50b2e2712694c6832c59349e2a996e69a4b17a42eb83f307f21c9c2834d21805a0fcc00d83f91a05347e4f98e13140534763a097949a27) (q (ReplayFast.packedGroup 6 0x1d8229cd83913090fa60db807107ea0fe41f44509891a5c7a1f4c7370e7232b2174c46d05d10d6e83d84c3209d06de03885e90bae06dcaa685a30e4a06dcaa08a0d19ee2b0c0388acd005a0fcc00d83f713b603ec076826b05d20bb4827846d20990bb6261841920f50ba61f983f520ce130c825426b87ea0fdc1fc906b20e211b482e41b785d209fc0db85090b1a2b8409785a315da1e4c66e826b033e276a174c1b70b462bb42c68ae10f2614242bb8ae7072a06841748a4f0d060a64aa242e9836e14240d085a315da0e542c68ae10f2615dc57383f307ee53cc8f98a6f0cf60a4caa2426b80e22b34c0081be836f540c5584107905e507a038d503054a17a42eb8727020e2bb40db811314a601c42ce89df0a9a2b5c1e68d2d005a0fcc00d83f90a1a03e41d4956115d2208c6898ae5066609ac4c3843084d729cc57486af104616c407483c312961e5cadf8aa081d30fd41fc87370a7101c608381b714a62bb44ef833310ea17a42eb8727054a0fcc1fc827f104a03a40d18a110b42143407396cd06ea0ddc550813900e106de0838aed13be0ccc43a85e90bae1c9c15283f307f206dc13f882501d2068c1c58a112d9a039c50141b78bae08a40838aed13be0ccc2f48727005a008c01485e507e6177c1fc83cd1a5a088c13583e9067a0aec0f081b70a1a15dc176835b05d2119e7dc8fe905a23fd21adc229005217941e68d2d044629cc43a82a507ee0fe41048aa10b2e2b942d88537142234cc07586ed046a0d6a0dbc229005217941e68d2d044629cc00d802d01f2344c57281b708ce0824550853787420f82233c3f707f2119c2ad867f0ab214da0dbc2a509ee05b40b781b72d9519fe90582d1238d156e8ff82d1238914de8e482d12421119e15283f707f242e485b90b309ee119a1f4c26b045200a42f283cd1a5a088c0838a730bae2bb44ef83330bd21c9c511834b051206cc1f490a888cf156485d43e9845200a42f283cd1a5a088c539801b13be00b41048aa107d203e41d08d1c87d30fe41fb83cd1a5a29cc1048aa10b2e2b941fa8e1315ae16cc51181b31fc621d41f9850d05da0d6c174c0eb05d10d6e1e182a507ee0fe47e38fb71f96156c137840a85db067c174c5a1142109ae0838aed13be0ccc1f3826a855b3d04513426b845200a42f283cd1a5a088c53985d715d21aa41468185a35a431411b9232820f09ac1e182a5020e08a408985e90bae17942ef82eb030a276c0bf881d2126261c2a689d10b660ba44a5963505590ba635786b113ae33dc4e541858bd2175c393802d07e6006c1fc8a2b030a09fcb0a8106830b0bb408382eb0bd2175c39395f511ae218c174818485db0bac2f485d70e4e0bb413f882101d10bb62f485d70e4e006c016814901f2041c1758d2b07e60fe42868577054a03ac0cf822902264f3c19e82ed103a1c4461a968f0a9a29f2176ca8528b6322c1cf8a9c85d70c549e78ba2855b1e4c4e2426b84d64f3469689bf066629ba135c5e90bae1c9c13589db14de34b441082ac84d70a9408385e90bae1c9c40e871104d60bac39b95ff0cb6264c46e97491a0626ca175c2a50452044c2f485d70bca177c174854d13a10ba61c78711103a0a941f983f70cb603a40d187fb0a6e0ba436f867b0aee119a135cd2d137e1c4440e82a50452044c1fa83f70a9a299caff899112523cf46158a5e820f09ac13f8a2f10422e8c4f585d70bd21c9c08389db055b57d446b8863030a03a6152802d07e6006c1fc814928e603e4074418589660a941f983f9141a27ec553850d0a9a039c56a810b13a5041e41082a5020e05fc849899311ba5d241eb82991742275a0bfc5e90bae17942ef83f507f21cdc39c89d11c26270a083c71110420a941f483f307f257d40d1865b11ae234c17487fb0e661cd439c88631172231c33f936d02fe15dc28680e713a60bb41758185020e069411b85cf06b622c41564a2f90420a942f485d70bca177c4dd8a4d151a196a135c26b1a5d28ae07c8cae944f46b486282351ea509ae9e785d713d600a42f283cd1a5a088c68985e90e4e0a942ef83151a3e0e8453b8d091a424f745268a27148628bc40e87110b6222d40998a2b067a5eec7f187372bfe261c463963506b609ac13891749a43175c2f295410d5134261f983f902e2342268fc5ab2ac25f124f5c38f04fe00a42f28d2d04460dd41cd8399070627ac5178d1dabd6201c9f144f1816e13c2689c59519e1340e2d08c6c99bb207c40e8ae6946f1a0c51b4ad18b6616c45684ba1974226ca636d54d15612ad61fa83f718552ac61f983f708c20294be24aa986725f6a4e2c3f707f22712552c8370dc929e61fa83f914f2384c55e4a8d8e6e1ce4bcf4a038b56143243ac3f507f2042c08488748a731ce443a453787ea0fe439b87391a3d0b263588df8854b14d416482a52f2a20242de44b587e60fdc22f97c504b61182164c2a50a6a17a42eb85e50bbe0b244e884b52aba58646928ad50a8e2b1a25ac2a50a6a00b41f9801b07f2340c1648a030bca177c2eb85e913a20a9401683f300360fe456380fb01da41fc82a84b520a10b2615285350592348429b42c9854a14d4546955d1a4a0b244e7853913b50b2629d82c8951b0a9429a961894ef1e543c98a9694bb10ac9a248e1880e54b2459c26504c20e7c11342a5854a167429bc53f0a6e) (ReplayFast.packedGroup 6 0x1cec2844103820611cc24281b713ae0a941148113077e01c41f983f507ee30ac92b89cb0eee121c93082dd219d040e0db8103065226da242cd2b00e21e74a818103077e06dc2f485d70bca177c55a89bb139627444ef839308e6275c24386ad0d065ba4b77897503024c12239c3bf00e20fcc1fa864f24ad0efe18a8071077e583413f43bf836e0efc23989b7051e26fa239c3bf036e0be44db829b13ad0efe1df8071036e26ec14c828b13ae605c4df43bf836e0c5403882a50bd2175c1148113090a0c5c4df89c305261d0c4eb84730c9e154c1df4485836e0c5403885e9005a0c5c4e181cd12a22722239c8310c9e1e1a1f4ca3715890efe34f872c85db01ac92b42eb8c3603341b442e990221fb2164c83328cd09ae35884870859094e1de812f1b3106de195810282ff1d0c1884103862a0ff2061c5b101da040a038d5030186121450882c904a605fc2f485d700e21c9401683f30036277c07d80ed06b609aa061c25301860ba42bf82eb036e0ba4129857f090a281a0dbc1b70bd2175c038872502fe094c3878579276a06dc2f485d700e21c940bf82530e1e00b41f9801b07f216949ab93a7098a03ec83d42eb87ee0fe42cb8cff13ed0ba612981b70e1e094c0bf85e90bae01c439282e9005a0fcc00d83f9276a4d5c9d385a5098a03ec17642e987ea4df2164c3f507ee0fe4174861d05910ba6129817f0bd2175c0388725018606dc1f985df07ea0fdc1fc8ac515221c3c2cb93a7221e2afc2468651157a550417442c984a605fc06181b700e200b400d83f707f20b243878aa115ae277c2cb848515ca03ecada8a108593094c0bf85e90bae01c4392802d07e6006c1fc9357274e131425e835b276a169407d425380e20bac0bf807107ee17a42eb872504a6607c9ca4253859205fc0db8071159e20741fc83f701862a4c2cb8ac90f260fd41df93730ab24ddc2d28a0104a61ab4358853884a701c412983f907ee030c549859715921e4c2d881b7103a0fa44a7894b1216234ca968a631a5a2aa44e743bf80e2094c1fc83f701862a4c2cb8ac90b620fa40db82a507ea11cc20e840712962b1c4c38e130eca29ec19389ce859301c41fb85e90bae1c941f983f5077e524a129c3bd0786214a0bfc07102fe2b3c1fa83f707f20b24709861d14f62aec4e7810904a628042d29541096a32aa129c07107f20fdc0618a930b2e2b243c981b7103a0fa401d812f033e094c243853994c60be456542c980e205fc1fa83f7059230ac55d42c980e2121c56585552c4d094e1e182c882ff17a42eb80710e4a094c0bf85390ab610642628071005a006c1fa80fb20cd156e12983f50a7217a42eb80710e4a0fe420c93808a7305fc1298071005a006c1fa83f90986136c20c80fb20b905fe129817f0bd2175c038872507ea0fdc1fc85a5077e55342df880b08fa14e42369381097a4e1a29cc0c3152256fcbe2425384a61694129817f0bd2175c038872507e60fd41fb83f919e20efc9b3949326be156455f846119ee3322129c17f0bd2175c0388725036e0fcc1fa83f707f2094c29c855b0c261c3c5088b210af64d6c9a1848d08da2b5c30e8ac48c270fcc1fc936726be1564503857f1641156e2f485d700e21c9406181b707e62a8454b870f0af24d9a29cc5e90bae01c439280c3036e0fcc1fa83f707f2165c3098aa115221c3ca49425382fe17a42eb80710e4a06dc1f983f507f2094c9af933f0e1e11b455a8ac484a70fcc2f485d700e21c9412983f707ea524c0db858d05d214e42468ab5157d14e61f983f707ea524c55a8abc85d30fd41fb83f90a22187453c8ac513fe27bc4e5425382fe17a42eb80710e4a030c0db802d00360fd41fb83f90e1e131c550859715ca123456b861d158a03ec174417f8bd2175c038872507e60fdc0bf981f269905fe2f485d700e21c941fc83f7077e4e6c25e817f0b4a094a1dfc071303d094e1fa83f707f2094c261841926dd094e2f485d700e21c94016801b07ee0fe49cd84c501f641ba0bfc3f307ee0fe49a5939909864e7a0b2c73906461d82061d503090a06dc03880c3140217a42eb95030e4a0d44152802d00360fd41fc8101121227cc0a1ce130aa903a6284812102c9030e0db83bf2a0605fc0388acf0ab604b415283f507f203a406187f9104620945748d2d19ee55345398ac50b1a02bc572814315ae384c54489df064e21d40cf80ed0815050e152867f028503a61fb83f90f1a1e5ca178ae4818706dc1df950302fe01c4567855b01d20fd41fb83f904a62b140618cf72dda29cc574861d15a22b94357853915ad094e0db950302fe01c4567855b01d21b7c574954d0b1a2b9412982f914e5094e2da812d077e0fd41fc86b1015e20144a788d1130a2b5c7098a8913be067c12946df8b6a06dc1df950302fe01c4567855b01d20a941fa83f90d5a20144a7886911a231b42c68ae5130a2b5c7098a8913be0c9c43a8a348cff21d44ef417faa0605fc2adc57718d905fe038817f139e05fc1f481b7103a1e5409683bf00e2067c659855b29e6298c17585b50591156e0bf83e9036e20743ca8351077e01c401485e5044a28ec2ad8a63018634b455d8aa90b6a234c4a580b719de533c565455b9966067c0969553119e59c4175cab5157505fe1c481b70e1e20743ca87c5134621c44cf898b025a0a94ae582eb02fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c40d7837529660ddc52c410187022894080838314e104c60d786a704bd04061d58381144a06cc52a81310202051452c85eb036217643d68795030627b41d4956114d6207c1d687c3133e266445c88c7054e5bcc44b929706b2039c534872d025216540bb43ad835e19ecaac418383060eae0d98a55063626f20c1c9bd033e06cc52a81310202051452c88b51976060c536855b14c10e061d581b314aa26f41c08a6d064e04c4080814514b20a9c45a8f9514e222f41d688b713da03acb7943ab83662954098814514b206c40d782a721be470c115921687030e04b088a168703078cb9f42fb835a45b20d9c9bd026204040a28a590bd606c42ec81ad035e226c53282fb062a0cfc19e8a6d142e1cdc2a0838114e21c9c3ca881d212626244bf87c3075628940d990c10462436a1d5c13105f60cfc536838114e22074080814514b21e5418a81b1035a226c5328737137a1504849898912fe1f0c33d810b18520ea45bd89ed010e3e4a1c0c381144a0e0e1d58296870326f40d881ad1136299417d833f14da150419e8a17062a042c098814514b200ac0d780190366515c4f680f901d63ee47dd822f0ddd0bee0d881ad061a2024a0f4101820204c60a28a5907020e0c0988a70852f06bc69a4101820229c43888a6d2c225cfa080c1010263515c4f64101937a040453684d314e20524385814514b206c401581af00320ccc07580f908ce04c417d8fc11f7a0eac1538a251f762954118833d185a285c34e829714d50bee0d781b10e16119c168868d075628941158ff6826306c480882d11f7d040629c82fb14c200640a4802b0e1604040a28a59025a06c42ec89bd0262067c0ac84d527e21c4a17dc4d32fb229c2098c86b118e21bc45f814514b204b40a4802b003226f407c8507062a0cfc52a8109054e04c417d44d3829200ac00c84d3137a03e429b455b8aee349a29bc14514b206c40d68507067e0d0c52a8a17054e03ac7de8fd903ca3fda283c1b1035a272452a831b054e03ac80844e1903e34a2269c71114d905160d881af0a6e27b42f585d9028a52cc1b58a7103260e6c26985070a121cb4270853981d626f2284c1b10abe4462270c1b1035e14dc0a294b306d6064c2838a7113da0e6c0168a690afa1382283c3c500321ba2270c59d2085134e4f6839b036200ac00c89bd01f203ac3468fc0828b06c40d7853713da00b4534812f005600641ba83a3073e29c4512857d0f2626f407c95cb01d621c44d1947f028912ee2ce85530a15051653885eb036217640d78a610e5a1c542338fd5046e1f22016c145005912de0d0837b07b6234c46388db10e204b4a818a710f2a554425b8c952a8a52ec11e947c896f540c53885770afe4fbc2dd8a6114da15344de953114c901d600d80b90792045c3a684d72dee037c03a80c6896b1f2c3fa87c8890b101c4824473855e0dca200c6230402528a1fec51f2b290fe61b7836b07ef19d4b6943f58a9e45ca1f9d7fb2db2369a1f4c7690ee6206a1dfc2312d850da635c880286b720544058784857b1cfc31742a589a612ec25b88c884ff2084b2683d6837f006c3d187a7306d044e30d8368820710047ae40d18d6e5db2038cf7b2656054481e402d836206bc3d483728053209c46c402383465f744e9401b803600b40388113057a154c07f8833037e008c2df80672c2209fc1c5802901a203bc0788506805300a44138103054a273c6599532857b5e1c03841bf80e25e1c089822900521b1c038802d0bae179400d83f507ee121c419855301fe30ac2df89cb157603bca8182bd158a1aa41f4980c822700a40df8113090e2ad44e54113837e0a94089802d077e5c5c1ad80d101e20a940898029020601c42f480230bae17941f985df00360fe4ba0806713665844a8780a104fe26fcb99829302e605d49148d9524910efe15283bf02250d6e4e781bf854a044c014810300e2008c00d83bf00ce584413f8827135e06fc6598a01106616fca9985a7071e2b3a0dfc1bf003600b41528113077e03fc1ad41bf854a044c1df802900e20fd41fb8487185620cc2df8abb0b4a1634a8189ff157e2b14097819f103e0e6c3c981be877f154c038435b81de034215ec029020601c42f485d70ef61ddc39687e120621b2c81940d1820601c41f983f920e240a43bd835a805301c469583bf0c9e0af4068802902060a941f983f50db20d0c13f98172f0a495c035828b14ae0e2c08495331042540c53942bd857a0efe0148a8101a234ac0818071054a0fd41fb961104fe068c6158ac10f3a2b4c2038b68857b0af469540d180e234ac4eb864f0bd200a401682bb01a2040c2eb85e507e6177c00d83f50f3a33dc2a989d1139603fc20388f10ef61b62068c0290bd200b415d82a501a234ac08183f307ea4a2c94e92a30406107495b402980e200a41a08d2a805300a4695425584aa4382014c02900e2193c1fa810307e61b62014c3fd00520fd41fc8e1313ae2b4c08581a3020601c415283f507ee0fe4092885f1242154c55a8ac1080e5e2496e87f715ba54cc2cb8cff09c22de215ec0710c9e548a014c103054a00a42f2811321fa08a415e8d2d044650c215ec2a50206034494585e9005a0af41df89d707ea0fe47098ad302160a94081807125fa044c3a183f70b2e2b74b0f838b1c4e2ba21dfc0710046006c1a98066836f) (ReplayFast.packedGroup 6 0x559c54f402d81520404a2d8ab705160bea00cc0a9020217ac0d885d9035e006454f8209238642b415382d1150e47ac1aa8726803302a4080945b156e0a2c0d791af028a0c54a2d8ab70152040414581b1035e0dac09c8a0f03420f5446d802d15c616c425b8a870252516c55b8a0f034204041e1802b035a00644ee80f9021203ac0c7826f1fb90516054810128b62adc14581b1035e05dc1048a9f005a0dac25b813915c604a45438a0f0b62068418b814511b60f520bbd45b156e06c40d681af22d2470c8e682f1150e0d54575833913b9051608083c3036206b40d78317250e45f48e682f304de063a08ec32106462762054d45b036206bc054829714a20474138839506d604e44f3411d82ee02a414b8a5104fe04742f585d90e4e06cc136411d862a0d0451489b902120e3cafa81a304c6051446b82cf023909fe054829714a220840bb8101078606c40d694810c6226e40d183191392193c5148a4706421abc1498c9b04fe25dc8b58e31242a234c3d982f512950c662f581b10bb25e920a2c101035a06bc0a290c684ff04040d681af15ee4882136c101035a06bc18c41b384c604040d881ad035e4f441688145a15a09a484b40a982ee516c0d881af156e28c46e681b304fe2a2c016836b096e0514555812914ea16c4054945b13f2040401581ad0032271c07c819f01d621dc7fd826d1fb902a62be80a913f10d560d881ad070509fea2d81b1035a09fc53a835507070d044e44355a8b62adc08085eb0bb206b40d78ab30e4e1c4418cd243231e09a48f5427f854e098e08081b1035a06bc8e1921704d245e20d9d45b146206cca2d8a31156e05141cd89f882ef516c0bb8297146105de14b810104fe0a3c0bb945b0bd617642f381ad0bc229445168271104245b471a90c703ce0f5c46d88d304c6068cba0427f852e284a138c3831461098e08083c3036206b40d7916d235e485c0de827104de0d545149635031e1cc460341b383665cc20bbc177144212dc54381b1035e0dac09c8a0f020206f4a2d8ab7051e06b41c6916c82ef06c40d7836b0272516c0bb8263071e27e2131c39b02ef516c080826304fe06f40bb8a1284c706c40d7836b02720db43c684b7005a040453a8a2914fe28644f8828f034215f4131427f835a425c0d89179035e0dac09c836d0f1a12dc016945b04fe05dc18c834522f905de0d881af06d604e40168a1b143a278441081a102ed098e0fc82632a8909fe080972b1462284c52089e7063e15f4168827e896f06c40d681af06da0dac407901688cf45a484b8237231910c608081ad035e08241c3916887d7028c1d342638cf6098a1d4d80b07610e0e1be8a2c8703226c2aa413194622adc1c38a8a824316742a985b8821b04844c24101af220402074c73b01d10406a818131144a040452d8383021a0a641f5410d821a04c4080838114d200b41d94381870629c41d48131144a17642f385e1035e0e042bc8a612a82586c53586a914da194434186392b390e06538810114b60e04218838302622894a9f868307d75504535438394e210c40868381026228940808a5b13da0edc0168a690afa0e0c41b8a6b05321c6a1c1c131144a040452d838114d204bc2be83a9086217ac01581af303616fc53084af07d63cdcaab83832a7e236c46a823d049e21c44bf90b702b2131c0c143eb8afa04bc3c98821035e19ec22b83eb2a7e2f841178241216e131485743a98862043409881010146540c1d4802d076d10c60808a5b034626f21d4ca7114d204c451284310d0629acaa083a913d910c60808a5b1042021c1c083eb014627b21c1c3810202296c41081f914d200b425b8a58821b0e040988a25035e0e9c1c191bd086208ac0864431835e0ebe4959116874f06bc1d383ab075b3ca411790ac875708ac1208f42874f06bcaf04383870204c4512810114b606c42ec85e7035e021c12f8a6b0d52209c14c91f5235e485c8638a5906aa53ac4f68383059e28fa1c0c131144a04041c58a5a84bf1174aa64177835e097c12e867b010e0faa0abc0eb024d04c609886a1014a2dea098c13102ae05dc69b89ec86b306c499c911305a24a520bbc5390202296c1c681a114d6209c1c183d911a6231c0ab83a714b204b41c083590f1a05da1d3c1b1035e0e9ca5943818202296c1c681a114d6209c1c183d911b621c40ab81b1035a52ec153857714aa20b40bb880f062604142de89bd0a6a608a0bbc10114b60e340d08a6b104e0e0c1ec88db10e252ec2bb8157026220b4b2941578262040452d8a71070227b41ca817711b6234c43888c7075229a40168a59076a585c0ab80e705a614221d4c10114b604bc2be86f51379055e0808a5b072a06840968157010e37321c0c3810707040452d832b13790e06054838111aa25fc46b898b14e2051452c8a6b0f2a040452d837d005600641c18a610e2a57dca3c8a690aee04ecb8043838202296c41381b1035a586c53688b514aa226c2188a64870305dc53841b381523732098c13114e21c2c0808a5b0bd61764393872d071e20ccb0d855313da05dc46a897f030629a42c585bc830715f426641778202296cafa89bc828b06c40d783a507c104c6535817713da04c41d387e314b204b40808a5b028a209c4de8183010e2dea0c1c10114b6068407581570f362354af94177875e04c20a2c10114b6)) (q (ReplayFast.packedGroup 6 0x121622a874486db5c941b642d393aa0b4c7e043c1890e12144b5410987820424b584985a95619b423149778c12195a4bac6052ed125461ae89b089d313a4bdf494f9d0e0b4472a45e5ae8a59ac1a0870c87c7188c20086dd0bca0f8c29b4303a84220d4afc89a721c20f920ffc6b910720f141f380b7060607fc3734303a99e0f9cab086b910720f141b1807f16da5acc11294bf0ede60d20afc3c5060a0c0c0af8b6c92971d0c80e463b8c760cec3b1493584ae5dea0b0c0c502c20672495c8150c52518420a4929af661c92493d0ff08b243ca47bc81d11ed1e263768788921743a417890a082c305843744909a3a6563a482c05f08291f36006800301151a560d687cd0fae1a54a5085368dff20cc2a88da289af177437f831309ae542a47cc66d04ae08843e194f691d700fcb2248d980aa0804a8348cf806a3832329c5d50ca5233634986e491931404b6748b78c1622da463c0132b61230e27b9716917f4ffc4898ee6917b010407c48b985de0aea45bc66d0fc6095c35448b18876003412648a18cc2111a44bc783069d21de14996ee90eb0ccc78e473b8e765c7a437c6930d3614da41fc31507ce30423f5c101036206b43f5883f04d242548c582d122ed00b6199831b065600b2434c2e72021216e4e383171381214e3a08788907f06c40d791c121560b448ec48058a8260423fcc1b10fef486493682d1219d1fae0d89235218a0b4490a47a98afa1ea23f0c4071ffd1f2e8078ff705a23eea2ccc599027651c23e4c6050d51017e02f97048b57028c2d587c58dde05d23e1c0830cee088a169d11905a6437a060c0c1005d1ece05181728f5304bca4297d52fb51e86ba2879da3a601823ccc5e10bb2195a2cbd62108a6165a3cbc81510161e1a3cac58b0a9a16f2068c64f01a11dce02480d909de03fa0dbc6252fa5043608681b68ecb0cb478096368037006c56c476180362f3a39fc01b17951c7600d871c8e7b006c5ea4731803620fa142c01b05091cbe00d87ea80fb006c03e408f8036023a38dc01b0f4110f600d843c827f006c09f47038036464237ac01b2aed1bbe00d95748ddb006c39e46df803654ba363c01b306d1ac600d8cb48d3f006c42d468d803655ea341c01b194d19fe00d957881bf006c06f465b80362c8a07ac01b01e918de00d970e8c3b006cb84461380365872053c01b014d17b600d88f88bd3006ca4145e58036579a2efc01b2b21175e00d94ae8b4f006c4d44595803651322b2c01b1141158600d87988abf006c9f5455b80364fb229cc01b0e5d00be00d802e8a6f006c2f645098a1208acaa34509a16a08bc79844d589aa4f62283c7b90d15138612082431f19135612082431f6909d613a90c289a735944b19654896f1634a2e449d869a3044156417782ee118a239c5710f49119e40886e6886306c40d68b2e85e7151c1794183872a060a054c0a9143d0b2e1ba82ca83f30e540fc442d907254221f5c03d1b390f863039760852f209414b43d7918609fa138c5eb04e10f56b948018841317ac1044121906604821d3c13d08e50e0e01e893486ef153c24e436b8e0615921acc6030c6d0d56b95810084ab01dc12a43238076378a18cc6b108590bee1c491f085eb14fcbe742f386665d3a153c53f124d0a5e19c8b8684ff19c44da42718e8e2e9a137c5dd2f2d09b6410865a84c70caca39423bae5a419211bc81d2ff908263a389ac836723aca1b418f86ee335a0c3c3212c1105de234859908910516ad790ce82633cfc1198f24823b4f0c08e8a828033540c00c40a982020a3c1488aae805b2acc1aa8a74803305dc0988577028a00b400c80a928b60404aa693ef030e082454589f515322a6c14581a10d5e1a0c31c9346830f17642f380a904521aa40bb8145005a0064a2d81af215a47a412186831532282455795512bb6555a0bbc02d07d602a2098c1010152516c0a2817715160a2c098802d0b4a48f20bbc02d015204040d7820923ca05dc0c391e882ef06bc054802d020208248568243031d04c60a2802d0152516c08081af026227e44fa828b2acd04c60988145005a0064054945b020206bc0bb8a8b0412554c85691e5119a231c453899909c22abca658aa312e2090c1d5845d23d105de098802d003202a4080828b2aae234c43688c72aa605dc0d982370b1a444a0d9c0a902020a2c00c955711aa25fc0d9802d003212d43858358836702a4080828b035e46f4054802d030f11741d341778262051401680a9045204042ec85e7035e47944b88a8f02ee47a4a6586a882ef051400c80a9035e1a0c11d8a9908a61d12098c145005a0064054945b020206bc0c3826328b602a400c802d028a061c08081af03662a2c104843123ca04c422e8176830f04044fc8a0513ea0a2c3c982092a2204cc0c388cf119a282446888a70ac225c4219874513f9098e5558a9510420a2c1048c4329ba093c85641b3825e00b400c80a9020206bc410828b034232549bc953e831f19ec8de4145835e00b405481ad026205142338177805a02a40d78177215a47a412191bc82ef040405481af04d246f20a2c1b1035e0db44039584826300b41d380a8805b0064054822928b606c40d78393073a04c41f089f8803302a4a2d81b1035e2adc00c837907222a7c1f08a0e803302a4080945b156e0a2c0d78019144200b40de8a87096e) (q (ReplayFast.packedGroup 6 0x258c28340cfac860bc427d84ef13825e0cb2189e105e213ec005814b13da08040f180cf214244ec027861b089a450c8ac8faf0d9e223c1df82d9058e099c85c911110b643a2067c6f12f06590c25982f109f6002c0a589ed0eb2144c20f81c5019e3cc48a484d32caa42d44bc966d12263982067c6f11e5e44f4124965512f226044898857019d071622691388297113c4df400bac860bc427785050a0213ec4f689e1040212ccbc1800b142202c422d814b225e44d4895912d0eb21b3c32f85f90f721bc4b2a89630d09052e22d89c10296456485081a7029b186c43e414b8de215643ac8513091e244c4bc9655083e4ff2005d64305e213ecbc1800b1e663cb420f8f3080170bc4509964309de140427d89ed13c208040f184b32f06002c0a5814d225e44d489687590cbe1bc4b2a94010cf105361f7814d22a2427c32f82490bf21ee40d3861b0ac6111c4ae86eb0de6222c873891901ae22e20a6c6f1029a4564850865f0bf22fb20a6c6f10ab201bc3ac85130b8e123c163891b122e244c42688fd12f2597c21d8717217e429c87687bd1232445c17786c882970fbc8aa9131229e428c8af85130de2069c30d865f049217e443d85cf109e2114067c7cd0925002e1788a132c8613bc28084fb13da278410081e309665e0c00580b1a28a455420f913080170c8c0e5912f2136375c895912d0ab202c4238846f0016099c13490b10cda033c4a690e3126a0b6488440cf8cda245c49f82c70b02438c3de89352211002e2ac87591bae002c48d8915122e213449688fd127e19e42c085830b92198c3db814d0296071cad6831b0a95002e37885591bae2534247824d21c6145c28a80cf0016240c4a286790b02160c33187b7029a5052005c00b109a21640e287cd05de0914117910921621b261ae95ba81631bc42ac806f086e240c47f88fb10b221144a0890d091e09342c085830912145c28a800b0f9a033c3db87b1029a1b2414680b12829072e4e081cb213a107c85041cb8ab2013c30d8a170b8a171c33c8513120623fc4268859108a072c9e4824d1216099c13487cd2172280c64b4a178c36013c03785590de2003c32e8665142e450c85c846d086e240c47f884d10b221140e593c9049a242c13387cd126a325a50bc6f10eb2144c163848f1236244c426897927921c5c133841f0f7a42d487289352219284eb21850509f65e0c508d13722b6107c8a54a0f848226ca448c9b30b8a2242506d43f27ee5a0a504c91310ae020c3e68494940f1b3c72d8a05a892141a24ac5cd0cba12542ab84489403171c0dc887f27fe244c62786788b8f15642e285c70cf24fe4247400da7fe244c21d800d092126ce01a8d3f13fd224603796a913fd216e1ae967685e30bc4b218fc910b616ec27f872290b713e4391c2dd20f514b62ad852c85e3590c02182f12d4a1c8a016c02d10b50bc64f989b305e20b7444849f98d9e141a448c9ed13c208040f1964309665e0c7e78fd31f8a3edc6c786cf034e013c30d83bf1f7206bc4488f0f018a025c22785391f8e038443e8fca912306bc0f180870492119444780832cda19dc133853913f2089a178c9b313e627844f6820103c65e0cb21845b089a0b747e78fc51e1e3edc7e3806f1402224448c93c905e2099c7de82691f7219b449a82d91f81280e3368934940311b44808437083e15647e684e31f9527fe01a8e66936727b44f081e32f063f5483389b308b6113478f906f13f700d4120846d00de022c427885727fe221c21c85c5037126ce4f082011fca5e0c833861b009e3f544f989ed03c6590c84786cf0556090c7fa888f035e099c4d980832cda59dc29c89f9894258824d9c9e103c627b484786cf04023f94bc190670c36013c7ea8243111e099c1558ff5035e36f44f980632c86010c232906f014a0314b69984108da26cc33a8b1d0d1e0ccc63849f38b3a590a4f6c9e104065e0cb21804313e627b44fd850113f127ee4fd84fb0b7527f606b80f501f127ee4f989ed13f33fe44fbcfbb05ba403a4f6d6a50a0a27b24fac24f0cbe16b24f9d0cf2452400c28282dd24d92716912916b2466069c30d89c48f1301f43c449c5a46a271491749f1883e48924f6d007083e3ffa4f5c223094e60d24f0c9a708b2590c466d54d02421962359c6b31199129eaeb82230566176c25386549387270c91649dfa45a43f44e1c1e52309269e4e195fc87eb590c30483f5134e195c271861f0a6527768a193af05a24ab24edd0f9245207948c149d9a8164e2c14349d7a74e13bc83d414596260512284d521010e14248678235236d274eb3b89d1ac4259b24e7cfb1083e3e5a4e5c701057527263398448837f0f1c0df881a938b489c43e922a85d70fb417549c380a2031a458c261039121f62fc865f07de1564378887d0b9e23f442288b0822727040899159083e4522089c0cd07de197c4e1841f22963cc4089909c9387197c06683ef21423ccc8ad811380de00cc37885f9022527068a0841f22990bae37885f900de00cc32f82ea937f44ec89c841f225126f61e288392e2926ee17082e3201d26e68a281511e6126de79390ff02a23efa4dac0c72e66039430949b3818e116404b850b01c200ba0a0c141135f04f401749ad814a24724d4c60911c61adcbe149a7ab9a45cc4bb4999a59a046c8274993a67a56aa4b5d73924ad) (ReplayFast.packedGroup 6 0x116c22c844f011a13e427189c5014a553432c960d03910236001978306ae00344ef841f13b5012eb21860912ee195441886b30f11003687a918103ca4892005c2292bae0ab2000c00303c60d5cafe805113b200740008229055a575c0584001af06000c0f195fd00a60fd402583570002039c021800b08ae1134006909521ea3c9c87c89b721ee069c1f68033011a11b4037884f107a4ffc06680cb019e10da006c2e702265a944e1800d03ca460420f9182801b27c4914400b8006078c1ab95fd00a2276400f801d0002590c021800d05ce0b3c08984ed09fe119400585db0bba187c22489ab2c420aecb3b92892382485494782ab22ed044e8c581e524690036bc183570002590c87a800d21fe13fc27384f30896044c4df400d8006078c79395fd003a0004b2184b30aee05444cd846510aa002c4a085db0892155c2c140038002039c001870b001a113c225844d01620b9cb1590ff218a3c9c4db9103011a1b3c42c89670a0d05362a685ba816323cc0584089900e16fa006c003000258a4006800306ae0004b219783029a022417390f68113022417390948113022422d861b034e107c17384b3220643fc87e887d09c643ea044c46d07da039c17390951e4e26dc0d3804f0c3600cc0378089109e23b49ff883d081a10dc06680cb0a22033e2ab90fb28564372006c00306ae0004b21978308ae139c22c84f3019e00340a6c2e721e90036173800c819f460c9748f6d25b64be417592f080070d5c0008003089e112c22680cf00865a9422585ba819f441498692351eea1354989801182a217f4bda400babfa008400e844b089a113cb21860912ee195441886e52e16175cb99849e80070004b2184b32f06010c001800b25f65a94276922923064b6c87c92e925ea4bcc97881a7009e0fb401c85590a260334248891b111200440378f6d08b64be412197de81635814919400b89fe4bea001c0012c86000c27f845708b244149898f7525de00e41278ed91cb5000ebc180430006489491a96a5083e48b2001d7830086000c97792d92d4a107c97540038002590c25997830086000c05896a509da002c87a92dd25c23dac01c8241019a01bc04588bf109d002e236800b02960032058d2e7220a27ec7ba400380025e0cb2183fb08b6033c23680b1000613e4271910526264c0436782430bfa2832001c41f0006511498440b1924e02c498540cfa1ea4b94058c0390d9e28ca001c46d083e4bf498396830d9e4ffc87e82430bfa2574a1f40018086590cbc189e10406000400180b1019e13ec2829309083e4b9a067d025206a5a9420f902c816340a428292fa800700044f689e10402080c0f1964309665e0c318800301624ba4814918325b643e427d850109de069c30d860103864bd497885130de2156443e848f25f2246c22d88891eda00d4b3940b183c612cc227844d1eda40a48c192db21f254a497c80351cb613ec277804f0c3618040c4887f03864bc413489130a261bc48e8848f0aae59b2001c00113da278410181e32f06590c00180cf016214042259026816340bc97084fb0161033e06790271f7e113c2268a4b1e26281c81940cf89f613bc0a681c5083e15dc96c844f089a033c7b58a0725c907162bb92eb089e11340678f6f140e4c1a0a6c00d21e9000e00089e104065e0cb21800321ea3efc27d800d883e43f2001c00113da278410181e32f06590c3008a0f0006003427d850125c202c620f9302801b3c4c22c902e800700044f082032f06590c001800d016213bc96e841f25f902c6816841f204900369f484e32055000e4f081e313da180450781a500020804101964309665e0c00193e91fb64094789861b08b621f4819400393c2078c4f68601141e000410082032c8612ccbc1800308b63dac005c41f1edd000e2ac81a50006107c8c2814d260d000e30092e50d9e090c3dc943f0b02250c4b2400193da2784b2182f109f6140428284ef001602c40e2800305ba5e0c0009387083e4efa000c1e300024e0420f93bc8003156400686cf048617f4a1f895d12ce4ffc444843b000206e2006d38d083e4f02001c1c50162002cb2182f10a0a27b44f081e32f06071c9dd850526fa141428084fb096600340008003276a072c2ac843b11fe21142488513275d072e28289d6801b17f412181b910fe12cc9da89d7275e144c2ac800c838f0b7400541c58162002cb2182f109de141428084fb13da27840f1978308b6071416e84b313ae4ed49d78fa926fa15642898035048228020e2c2dd139e0904507814b0b8a27fc236884f27022ae49c3414b84822242058c00b05ba02c2067c22927ba2744a4540b18016590c17884ef0a0a27b44f0820103c612ccbc180b1270246649b8844f089a13547cb937d271a396c15586cf10fe221c06791f68163590c17884ef0a0a13ec05893bd083e275a058c00b2c860bc428284fb13da278410081e3096602c49ce91a9089e113426a8fb1275e4f0472d82ab0d9e21fc443920f019f28242d640b18016590c17884ef0a0a14044f689e10402078c20f80b12776090c2fe9395089e3ea48d18035009e186c0c4826704d2274c90440b1889a4e52005d64305e2141427d978314225e0cb2182f109f6140405897832c8612cc17884fb09de002c0a589ed019e44bc796912d22521d64378844d225644d436782492caa)))) (q (q (ReplayFast.packedGroup 6 0x8fc11583ab08b6476c02594cd1706109cb9a84192f064772087d8470c4e1c743c7404b87de043c0258229048a5d44118822d048e42fc6fa83228463043c122975107de012c1148dcf222e08c419190ac848b0fbc087804b048a576422d8b83077e11bc1168203008e1064858446f821e0914aec845b077e0fbc5c1804b040611c221ad3f912990fbe08783ef2ea210d41168247217e08a4b6985db30821f0c8b1946122925d742109134886b043c1f797510452445c11890ad2da6176cc2087c3222a5184886975d09a90fe61168247217d0fbe12295d91706043c22d83bf07de08b421390bc87df0914aec8b83021e116c1df842722290fb626a9114848b043c1148245075b575c03d80c6848b0eb411682451e450efe883822d215d043e0258229047e08ac1218241021e0efc087804b045218141f6956128aa0f94bc5877f0ca10fb6087804b040608fc025810f07da5764115845b23b629142698b8287db08fc11483ab2bae005400e820300cd0efe8f48e851f020c8ec2096d30bb6174c33a943b0406195a178c6db2bae19b4472807f07dd09d62939580821f043c121823f045209d43e195d930825b4c997933b28c2176c210975d264509d60878243045608fc24891e8821f08fc1208f7f1ef6090c11f82411f02109c2158f77077e1834201964f09f63e0c1738f14809708a421a87c30646043c885945f05e209d400c83f92bb26104b698077018a445ca3085db221a5d74367910908da11bc02585390e0a0fb21fcc229086a043cba895d70cda005400e807f04420fe430280670a2613b224fd73b0c390fe60879751064644541fc8205045210d433682210646043c8868019084e108488391090c1a18b4aca966b0a6e0ac438643f9886a08a408797512bf2575a087c24328be08a421a87c306460bc413a8019093e382caec98412da601dc062840d264e51842ed8675043e4cbcbae932308da11bc0318205009614e4341868f021e03841fc819d15be071a24fc241048610d419182291f02575c3368015003a01fc110849f00ce1414289c6db07dd1416121832304823e041148435093e1814276d5032d31127e121832304823e041918229086a575c00a801d1efe019c102866d04423dec00c842708423ddc7bc860d0c5a5654b35853727a61c32206c03f00aa1032237cbff1825111e16f9118881b5b4c03b85db081a087a21ac447064642b41178f290462445c22d9107221a11bc21a8419090a442221ac323088e42b4237822f1e524434118911708b6441c20c91090c4210d444f980288df111c191910d08de445410284d5093e565226ac4212211127e03080752cd5111e191822b0756090c8f4845b23b6111c5c1849f09a7106424291dc893f116c8ed86051c2e08a420c842523ba478cbc18621086a600c3a0877d0eee2f6422a86a90f1e5182248d1e708b6476c2138b8288df0c8c23790ad046208bc88b8f29221a116c88384718832011c884446f864608ac12183ab23d22e0c22d91db0832011c8ee444784860c8c11591e90756479c22d91db084e4782191c23f045a091c1228323217e3c8c237844708b642bc85a8419186e42c2237c22d047e0c8c1228f23048e42fc237847108b642bc85a841921621216242978288e3181422d8651215e18848588419216911be116823f064609147918247217e111e85e90b508b6109c857432384520c8c21dd5d700f657640634437994a0a3468b43ef8032191430286dd2ac614da191c229048e08fc44e8df530825b4c33a83ef0646517cb138a4487df08a444e80772da619d4c20827507de517c025440d803200bc0f0813d055e0fe2025c077043e5b4c00c803f00c61a0c1fc804b16890fbe3828247047e37d444e827507de0fd6347978687df517c00c80c50a7202441f6c10f041d0c8ea2f8a45064620c434786e086470c8c13ac275047e08b412382452156440caec8f26877f536c5d5435781ae00ba191d45f2fc60ccc59642f184ea07c40f581f7212e236488a42eb8d361a4c363801a84eb43c411582430482473496395d91ed1032e065827480a30144b20421d88b24fba0e1c2db05be436a000d64302420002089c2db219d000600084592a9a044a025c2af043a00ba000c3570002012c089831507ce24745a281cb0621044e000831506ae182417581c302250bbea9494e124d5070e17586090ca2187c2f08001062a0d5c021809703850bae6688000855704fc2b841898faa5c52025c0210312000418a804b2c220f9ca0f945f30061f7cbc5404b88b6247422b8001062a0d5c15581b10616012a155c45b123a115c000831506ae18240258311019e187c3a3886e823b047455989c7064e29d2025d3ef16890086b21802109e62332010c001062a0934afe802106ae010c025861f13565e1c608424dac1a0f9c32c4189ac86093427189f303120d5c052973308ca0984b3696210ae259dc40888c08137026c232808304c109364f985ba8397202440a86e4828f051c0ce41c781b604620e2c2db05be452a0c4c6a108b600041ab81892c85070e36f8b44831318240908315279e044e48e8b45019f05fc188861f0ca1000e3df87bd2775000600082032bfa014406384590002080c00185ba81970b9c446408da3664962001c7832a9a1962000c3572c8612ccbc1800303c657f402889d90002) (q (ReplayFast.packedGroup 6 0x5172291c1190a4618da00ed5d704fe00742a5476181d621ca3afc70d2b291ac6358822b04823d121b2c3650441145e28b822b04823d3a3a3c44309011c9e41583ba88cf201c233471d97a22f345b545998b321eaa381c83512951b064d783b88c4f051404886cf0da608ac909405f80be105a2cdc6f70e5617443a7456ba8de2c3a248c5db039d0c0e4078361062509ee107831b065612420ffc7390b35007e00f82290ad653a4a608627016a1b04a1096d4803f15ac0258229003e508405a80b70e8e0a1a00fc56b003e012c11481ff074257e405b82252c1e176ca514013803a004a0ffc2290096007c2b5804704f60f2c3af801703fe22f430d870306065dbca1295fd0e3a09264b0824916811c769ed817d0d9a2ec2381c56b003e08a40258017117a02dcafc8047016a1c7414387030772528c021835d0ba21774393899c8ebf007c1e5804b045200fc50a96452fd11d2ebde91048e93017c209474782be4f3a38ec82f0e330d2ca0f46eb8bba526a2b5d5030ad51b8602493f48d9308a41dd427baa0615ac11480b7139a09ecaa18229016e273402584d5079615ac0ce801f2f16513c9e746bd8d72099c08083cb10621bb440d46b19e5642ba117cf2d045e42c233cc66904371e8c29b401f84361f0433c40138026007a33cc21b302619e2342d5650e9214da33cc21b009608a4aa083ba8cc7447421591228cbf53e41dd4657999e1cec6874627a9d2202ca0f45e9aa3e0dcc3d385368b8b34145b5832119a516ae0db841484f31d2c3a3853684df1d9c58042318ce6206a10dc2290b8a086c13c85c7046208140e688f327b654a4369820e8463018c03280b704ce04041e5804b045207f4adb976f118204ac05a85e927e20d04118826f0f9e16aa2e3c0a304525394025421b8452086c2e2d5970b8d086e10d945889c31384beb4231845207f446088110462012c1d882190c4d086e2e2821b0463099c080804b04525304a7481d1039a5b54408812b0bd21e5c37e87192e4d086e2e28279298a0f2c025825500ee099c08082290c4e08140e8827b07760ec410d871d0461189e1e580b704ce040429c80e100c60194025822903fa23041dd881502561b0435e85e90d621c7438445c584f208a405a88c103a20734b6a85c5168a23ca2e2c229016a23040e681d12daa53a403180b704ce04041e580770b8a1bd4607861d968a1b622e2c229016a23040e681d12daa53a4032804b168a0ec410d85c48c37292c78782491fa508c630882308b9f1dac3ba881a84f309e4acb82290b8f584405a88c103a25b549e745638a12158c11582411e9e109c7a245638476145a13cc267020208a42b182790ad608140e883cb0b8e2eb4351822c8b8f02dc2e3845b018d171e114804b04ce04042b18279040a07440e6856b0faa1f7c5a283cb016e099c08086d9181e559435187608b8b53a405b97110db213b460745979f1e3e1c20e8fa48ad708a42b5804a8b0319b429b456ba98a0eea2b1c0b703fa4b54460454b804a046228bd0bd045e3cd228ac5471fc1144e1688f648a0b60cc07244ed84ce04041e582250ab650d226ac36300fe5aca269c7710f02206a248c28d192506460c88683113111bea2280e487db1ff4990932d083a4c7a1dfd18924090ebe05c805a87571bb43c342959a22339c665810d1a1909e63608278848f201c1b7424590561b8409580b50bae1c643cb422d84621aa20efc333065610da0e7c1bb0c2a06742af9014821f077c377855f0339007e00f87028097012c11695b7077e0eac08783af00ee073c11480b7297a54dc143812b0d825ce4248865507da073c0878229045a012c05b8287025652f436083ab075e01dca9b84910caa0244adb8811048a5ce41df8247052a44d4236913c845b0eac01f875f021e012c1d583bf039e11bc1239115084e1084116446fa2c6109c210912508de44d21dfc10f039e5c82116d10708de4422087c3ab009608a411683ab009608a40878401299d043e1d5804b0452043c1df43f9901e201c3c343bfae2200fc38183cb045202dca7488a517a604f41df42458cee1124122856b0cee522c122978106dd0ebe0e783f9075d08b605b822c821f006409580b50cce043a200c6b92e2200fc38183cb003222945e9813d0abe036c200836f100e1b9a14acc23052a33eca2a83991a6111c60e28fc884f32054405812b016a199cc23871d0f0d091603b86772916165c224423f8c0a19b412241cf809608a411f822b048609040e78f8123d201dc13c80b708e252f4143971d02565f0c248c811003200fc03186830d620dba238c279048608fc0e7849108e24c72248c201265e011c20c932288e308040008047135109e6121823f039e012c1338229267607cc2fb82792b6e463430b80b7050e02d43a884711116254c32086d3265d11c69e49739264509e611f81cf04864cec11591e904823e04025827904f611c498e932f08424c8c030844f090111c6213932e88df113c3ce43efa5920b9c81043238c0a19b410083e32bf208920e7c04b045202dc1d581cf0459091612286a8845b006419141cf809608b41d588eb0452229403b8019039e027c017813d016e0f2c5e983bf81b60dbc40391ee848b0f2c13d862304890eaea2c804a856b0ad429b4323939a0a1c35180b50bd21c643c742458ca208c63768594845b) (ReplayFast.packedGroup 6 0x28c00e81c700b2002c0258229045a08fe1a5809f012e1a741dc8605296e1e64a5889bd0abe0c0a116c0db00b1075ea128a14838f08a400e8059038e24dc08780b4838f0164005834f00b20074087c7832c4d036e005834e80b3007402c800b0499016606d80b70796002c1148355003a012c0eb81c70126059c04e8059050e52f409540598c46016408741d7816e18145d695a5050e53a4a5882550d7a08fa0e3c0db0452012c0e3801d001602dc114812b11d60a1a095c12b2f85071e393820c8237190c0df8595076d036e0058a4504be046c0058a45012e028c04f8229003a012c06d86491062129c37283b103ae048c07d411b80162914051822906aa007402581c710621acc398811b0db61a740df83b68237002c52281c71062007411480970c9227ac3218b2d0146012c37288a3048609bc40c83b1142a046ca128f5106be103c4c7836c838f002c522825f01b708a405a800b01b629120c8c0c5280a14e2005c01d04064f3c005411581465afa06dc04b022a1b92005c01d045209ec100800b016e540c4e6400b803a064413d85c7045209fc101864705121ddc3be876d040218140e3804b1ace24745ec80cf0d521cbc11680db0faa127c7a0800b2e3224d446f870885135e1c13fc01d009608a46b3860530065e2c3ef87d52f9909ee2e39459049300741148f370f865d640d942458762610463540df812e14e406283c90d3e571406f819c84570a140e080e0843f1884ae6421b878e206c424821a83230644051822900965afc0c880a30452007432780b500961c9c3724191803a0644114864f016a08044608f370f861d140d9c00108c50646114801d0c9e02d410088c100c6012c48e954d2eb2115c1179495003d05f68908419225d007e11586b10832142200ec04b02fa007400f81910dc629141e28a15284a059c00b8767309206cc1444191803a05f400f845d03225174522419184be05f60c8801d003e012c11480172bf25cfc79b8223043e176c1e383632a1609241228a450ad60e842ef817c848b0644371422fabae13546e094b883230074023801f009657e44b982448233148407241159056132a00ec01d106e00741148115016a1b9a08ac01d009608a441896110322045437186e7045e0d6a08ac01f003a018c0c8822900960d4cbac827b1e6e1c140d7881502561ad41ad827f0566175c01286fb022a046213dc01d003e08a413d83ad0489064600e86e3003a1a740c887710ef60d04b08801d1062018c00f804b04520ecc1dd829901460a3214cc849078e06bc183822306ba307c40d80252bde04ac291428d803a091413dcbdb2f09091628b822b084214220c8c01d1062018c00f804b0452520410281e103221f8c122419184520074a40801f00c620c410281e10ed2584402583b307761a0c42480a3032209d660f80c683233cdca3b82ea81b709ec47a401d81b65e1c00e819100ca09d200ec0db2f0e036c41981912eb2007403280630aa61544b4f958101b6007c02582050ac622dc0f0401d81b601940c883412eb20a34bc382290096007c2a985512d3e56042b183071b820074269428daf0e09d66b3836484832f6435441c782020a3413a41918452012c00f80db2c22071ca4088330b7e0a640b897870aa603140318205048206ec0c886150c4e07844d087e504de0edc341819d0d3e23d4a0185c501da2f120f0c62b0f0e1d0c0f042998fce132a117c7e30995071e06d9611018a012c114834110665e1c2a885bf0ef605c422c9429076230c40d881c683bf024c37a41c780c60f1c341819d0f9e071c61840db81b608bc00f8299279e23d40ef80b08533019406d822f053250f41e283648533007c11780db27b6019447a834905320f24bb285491f5e0d969ed8f37003e012c114891d018e54a444c8c1f084e0d742e984e127ea3cdc0d793db003e08a448e9529018e26d4213842b183e13847d785d32d010c1e33a836485330a6431c84368483520400f8229040a064412140dbaa06018c01f822f003e012c11480db290208140c886270486090431b8cde8517025c2ad4241845e036c114801f290208140c89771048506460dd8615018a00fc0c896d300ee124206dc22900960a2c05183b901b651746ca943c81b708bc114804b003e02d414583c507be0cf418381fd018a0e84be0945d287a114ca3084590c22036c0d88c3081b71a0c120819d01b6272a183c0c5007e06bc12a81912da601dc40d819d0bb6178c2ad874e85170314031803f045e012c1148edb06920eec39f81af0c4e09d6080828b155d09061e38683033a0dcc40787a70f4614dc13a862e845f540c183422b845e08ac1208f46860f0c1c114978b0ed6152c30d476b8452179cbc5830700ca012c1dd861b0c1a03d49f8461b803e012c06397590166016c4b98562847708eca29963322650c1e18393cf060e012c1ef9584860f116c00f8063045202d402588f5060e132c3ef87d5040a59fc0ef881b29421b6421781e0860f116c0328229016a012c30d87df0fc61f541a483c9103610bc183830102c2267230dc04b0452132a121c24323ae08ac881424384865f9a0bec61b01d6327c0be4767803e08a406297c12cae0a2600f862704de05f41448b3501d62ea2360c13d033a036c1b94637878a031434f809701461b040ce45e78bce1764354454b88ae))) (q (ReplayFast.packedGroup 6 0xd8c3c882ea870b30541908c0c86f320e438c433193260cc45b1934108424d8a198d737083e2972197c42508523b5a194c32f06520cc45ac435b9c26606c6024245884a509a117d81b0aa9046e046811b08aa1d1422d80db001609141ad811b81b6023434e9773003608a4afc973f023608bc35c92d70bae0acc3c88618845f036cbf2411b803657e4114883f02361ae4159834b0559046e00d891d011a1a7406d9543093a0d8c60d40db81b6023436d86dd0c0a006c114811b06aa028c34983b92e7e06fe37681be836b494c923841b24c9046e06d808d0dba08a448e811b28b2507c216822f0f06000428481b5084a0db208dc08d0d26359c06d86db0dba181400d82292e7e1bb4aa0811a81b7036c051808d06f2036c36e941f0452006c11f437981b60d6e051837881b7023436d86dd003624746b3835506b65164a0f88d9070a4f8c06d880f0cd2372cb7c870101ae16621c2c0db011a0d6ca2c88d90dba507c1aa891d003608a41dc830306950d6e1aa891d00360d6ca6788d901b6203c0c5849c81b7023400d86dd1ace036a1bcc3550d910db60058f57219208d48d84365884a107c922435b923a0d6c1b1c08d04525314117435b811a181433681af0036359c36d8229076e0f8ca5e828886ab1a74046c08d0dc50d4e022971a860b1e1cb27878a853317442ee8724828b4dec9aa841d276d0236182808d10625034bc1408da8120c1441882290532002c00086e5301261040468145083207421a3c00b2b5d0c1e2af818a860b0c1400d8299028a0ac418381d085630ac4000430780161064619808c83a3002c0e84305803660d411482992da623aca5e421b835e1924321876d0d1e086c33a822082fb05f420f842522350bc6baf911c849304541248bb9070e2f22158d4a713510a86379914a8533006c11493dd05321924c0495f913d50a6611493dd00365164144d835054109fe584832d162107460e8924e84930de41c98bbe822b0e441ce838519d5037e7fd82e72485006e00580df0c9e006c37180d12f0a116c4b5401b822a08a408e81310cda092400d4233801625aa112d23f038b108491c401b822a047406f864f00c600641029785302e24743cb815b068e182c37e801a81bf0454005822501be1b8c22d828903fa52f4aec95a1038a08cc13f41c5838a48ea119c427236208cc8644289844a037c371845b0016081422a874500c2495a125c40108190716213923681bf089408a80190406080406f81c5044a0804a5e95d904060454125828905050a360058e1104663712144d56116890a0e00590c5046646b213fc00b219e08cc8db424b88b6002c91d923704965e0c137c4192471092e2429408838b0804a5e8225022a002c11481c52379089608a8229023a04c43368249044908e61c5839707322f22112c11504520474098824b047219b448e8019044a08140e681d52a960ac4437425f801655f2125c201297a0bc211cc11504fe097a098c00b04de04c41258239215104c6005813084ff55841a4427ba4ee109c925425f822a55845a2825e84eb589c34888ab087a155212ac2291b820952137c00b2bc1097e00592211ea6092c862411d801622748638f55049e490208ac229023a097c40096110229097e137825f023a5844327822900ca119cbc286b50cce5dcc34e83b307760f540e394f884df0474114891d07ae5e1212fc8010239074600593c6823b0744005811d0dc6116c051869d08aa1d14364824592d6550a08ec11d03a2080c1f38229022908b6925841924a906ce911922902e31064912411d84060f9c0d994cf03a2031411481852a9a2a940b88815048a025c29c984302390616005818483a301940e881b3045208b4b998467106e031caa686e70fce1ad4333954107720dcc0d8869b038d09560058e112bc635aa116c06503a206cca67800b0452192c32282030dba23641f38a272c4e031caa687e70d26519cc0d83b90aaa071cbab811c836b002c0da41d1a7ba06ce0d9822d2bb252f4aec81d1016e01dc336822900160194100845b09da598c92b424983fa52f413a424388564932116d459036619b41148274844b0c3c0958809102a4f9a0d9c1b3297a080437141db8bfa58fa0d9c6e304521f0c3a281b304520716c208aa4831311c40e28722825709e418740dbae2a52da05dc2250506188c05d40598b1a5452025c46308d200862c6966c803f09e4189401d8e1a59aa005c01d009608a4005801f0042181402c80db148a0f2c09540db8c0a0f14b0688350ede2f6406d86a882572eb435487df01b71f54b8a865480b318140ed91a50fbe2f5c1e2818880430084005801d01b602dc114801f02560a1c31194a300b23cdc02595f921c220ccc1e40db80b20922010c01f001608b200fc2f900b2007406d800b008e502401082290c0a57e44f5801e81b708a4005805901b620c437295f905664fca06dc229016a0164005801d123a24dc37288d91012036c188883f11e506260c481da838f14dca8f861280b308a4025801d0016016412181c70b8e097c09583cb29d20954a1d425f816a5c4405b83cb016a0d2c14394e9060a2db2121c00b038e291402c801d2f4e090a120c6050481090e00e81c7001619620c4c189282d08b632c801c838f071c11682290096007400580590ede1b6c36e80a30d3a0ee4b9f81be845b) (q (ReplayFast.packedGroup 6 0x5e4c1378105163631a45c88c5f13de312a082c01b106e606c05d824b021e0f9caa0800d2c4e08bca84978301a25e4c1378631020a0c2462a8b8f187e3132082cb29162e2bbc0ff8b1e81a30f2441b96272eae1d34386854d1c2606b4311950b19621c1c325871b0bae206a006c00d035a043c37180d1020a07540e9886f00ca082441b80b323dd0416096800c81a30034b1c806302b65f92006c10f040a02ec08783e7001a006c5f48b0517ea0bac068806b2fc90346125801b021e0f9c0068be90672068c47783dd11ae218c06883112ade2f92068c105024902ee05d80d10c9e04b2068c0d103dd02ee418810f07ce003400d81cb041a193c5f48b050176077437240bb841a193c00d800d160a092c5f1810f07ce2fa40e588310db602ec5f283211ce248a4979918304365cf2106c10f040a07be0e5810f07ce003400d8be9160a20c437381dd80d60cac91441cb9062043c1f3800d003600ec0e5940d10021b945f48b0517ee2f8c5f5806b034602bcaa696270aa255042c68bef16fe2fc40858252839720c4087801b039623bc373806b0d6e25ac41883048397003400d864f039602ec5f241cb8c9e006c0068b050496043c1f38be903460c84b13855106b62fbcbcc8b68838f1a1440d410f821e07f4087812daa9a0be441b835b2a16188c1c3410f8396080c08740cb81ce032a087c1cb297a0c54006801b17c62c141e181dd0792071c415810f069e1a74ab09457281a092c1d18b7f17d62f9c0cf80eb025a16d4057840b02162fbc44d89b11c26188448282fd2fe1071e00d800d160a18c418a8bf7021e0d3c5fa88392ac21c44125876306ea26244bf954d2c4e15dca349489096a1e4c33d8bf1154a162caf6806b038d0776087834a83af0a24c0e8c6883975fb4aa68837070d071eb678dd1201d06fe45a8b1881a3034441881ee837b071c0d88372836b1bec07241679c5e07946e44123836a0d94116400d82ce20ac091800d0792078cb1382f911ce22ac0de92d717b61554421889a837b553441586e70dca4f9cb9f82750fa5059e0de880b024600340f18bdb002e5534b13816705fa09520b3c1e32e7e005c00681bd102a06fcab08167018e184c02181ca82cf0f2450a81d72f72059c1af83b883972f6c00d82ec837f048c0de86b903c657e4b9f800d102a4b5c10681bd03c60034091891d069e0da204ec093013a00ba0ded7e5037a0be446c41bd824600340f1973f037a072c49b81bf0d3e062a0dfc123037a24dc0e581e3037e00320dec1e32fca048cc1a973f002e00341e486050dba52dc13c971503ba5584a0f81bd123a0c4c18196f883bb00340f181232e7e60d430282792bf20774106c03f060d077600681e32e7e048cc1a8279037f24740c541bd814608fa0b8c3612df1048e0f1800d051e02ec41886e5041a1d0cafc973f25ae589c3c183112e861b7a05dc8310e860f245ec86db0c861924afc973f0d8e06fc38096b32f72533c0ee8a15195102d61dd95ef076500360f1801b024602ec41f82f702e202d4aa682f9106e2a945fe845729221c640f18c4b069a30f40de89db06aa00320b8c0bb03c60de417b81e3017620fc1a6922906b605c217bc0bb05ee02d4bf242f783c602ec41f812300360de40f1834d18ce18fc91840bb90620a3c05d810f283d02ee0f1828f017652f4125812300362c6c61e8c4b064a06f417b96270f06276c0239409001a00041aac41922fd0bde8b5878322e10a3e41886e70d6e07be1c3954c8247540c0f183cd02460d34aa0801b2c4e0be441b853505ee07bc3188355051e30646238b8d18720684613435583c6006c1aa8123079a0d3417c883705ee0d6c0f7922902e30ac4bc181712445048e418954100360d541e681e3017652f4aa69627024614d42a8835b070e192432187830822276c006841907220a3c60c8b8d162a51ac62043918806488a1c3c01b0dc61b9c035845712d50d8e1dd9220817720c40d682f7299e1ae4c048bad298e4f9c0df80ba86b75d64619940886ab0cd418f8b16866f0e2462b432386f63262137c26f18f50bae412882119210a261c7838d173d0a0eb3483da84df319c5938b9d28d6324212ac35b045d092e29a9626838b0ea41dd40a7814e319c19a8b26814f0cdcbbc408d8c2a528200dc08d0d3a02340e286db0dba181412a80a72ac2006400d824b299e23641378693014609240df94b70c3e2854029818b18220d34141426f84aa023422d80a7001648dc91d826f011a121412a41c584aa029cab08019011a002c01f84670496116c0e280a3012e092492b837100ae26ba125c255014e023411495d9049652f212ac35504aa023405381310cda558411482eb0471095604680a7026219b412a8019003608a434d81c50dba1b6c19194bd11ca06fc14441c5814e002c91d923f038a002c053923f2476006c2138c59246d0baea628c1f29f107660ec82af005d08ce00c817902f601043774139827e15ba053c01b2e7e023400d8017014e116c02180db8c26031a053c0db014e550c2168232823724744da40a7811a1a6c349869d023620c406d801b04520bac1b1973f2bf20eac1dd83b3014604e41e3942528ee029c6f243639062531c04686930d3a08a460f865e85d7023434e82290996046c06d8831298e023434e801b0452119c373891d25ae0eec1d983d5068a) (ReplayFast.packedGroup 6 0xd3c1a283c9006257e402ed7872eb220cc02e94510891029e1e485de80bb19bc33984d2806301749e780312e7e017400b80db00860f14afc97330bbe003405381dd019e011c23081eb2dea516c11d905b00163654144910f1daa0e0a0f5d73f00ba005c06d804308c2118ca2c80a7001a07aa018c05d279e5cfc02e801701b6010c018800d014e077406780471856002c1e681ef08c2516c2ce85a31b2a08ec88786010372220c457829f090e309438a8c2083df5cfc02e801701b6010ca2c800d014e0774067804708c611840e581eb8b46542c0f582772f1507ae2d1835f2a15077632c87830499070e0e189f6819f017406793ce8393094c2138378819f5cfc00b80db0086029c194805d28ba029c2db973f002e036c0219733078a509448e96f70696495c48e87a1056224acb9c85ab045a226a054c2e521b50176053800d0486011c054823905f219646b39733123a30ac3bb83a30392092c48e8d6708c619643bb877d0c0a569432a868f0c46033c10784870aa2154c2df81dd06d607ac02e41c98cb21ddc6b384630c0a569432a868f0c46230423085510aa60dac42383ac8153269c231824305d6011c11d81f1123a359c0ec8315001a02a405384610aa620cc06380b7039207bc352869710060eac37b8dec83ef07dc0f8914685d7269c175401380d6004c0e442eb8486011c36c800d014e090c02380171ace5ccc48e83a305d60d3c1a2877b0aa2154c06380b7075a443c82d84c709b60c1c9a742eb8db20d3c3bd87810aa2154c06385bf016e0eb4887858d0b4a12ac1ea84270da61084175904a87ab4d7482b83a98832418a166c2cd05c64392121c2430752278423143a9814e090c1d4800d0cb21ddc48e801704721814bb4865505f2177431180cf08c2230c2a885532936492402e43a9814e090c11c9229218a3d4c9138035075202c491997f308d611b4bc192248753029c1218239001a1814bb482f90365044e08990028487269c12143a3adfe52621bcc3a921ad090e05382430653495c2a882b0860f0c1ca4d42b1ab02598c13fc6bf28c1090e1a783d703b30ca413f832b06663072053cd672e665e1ca1280a70486076402395fd0661090e2e08809123a029c0238531105a031c05b943d0b765e1c2ba800d04860ac41bc95cf0b1a167425483ad01fa0a92121c0a7008e16ec22b8330814f5e1c12180a703b30ac423140a784865e1ca1e834f0b8220b440480c7016e02ccb998d67284a15d448e800d081e316402180a703b20c44187cc1107a907660d6963903b20c3a053c34f076a029c1d14243af0e003432c85bb08ae048ebc385c1287a0d3c404891d02460c4460882432459048e06380b72e8a048a21bd50f04260ed2207c12304f60034207976884f709ec121c4370486491a21bc425085249a206fc0df218d10b6bc1812280cf5094033441f808e1964198440f8c0a118a206c047066109ee13d9264881711fc23e95e5032e2cca200d00307d70b9c93643a9a0160b9c94140cb81961f2a0f7c8332eb2583436c80c70b825fac0ee80ab0a6a15440f78c1708ee302201ec03d07510f9e41487ec87c74cac7d1814f20e9029e08e8265014d09562ed85d304a900860638021016e22c21ebd2232452109c91843a3a46648a491883a324410f569149231084248921dcc5db0ba6195202cc469018e02cc02c43b7903623044a443ad95b630021d4c03500723c5a1d1c6cb17110e86112923a873b203c4038784872701ac0e495e508c60e4ca744397902a2044384865a8727522c26f966c87231f0c9ee438798ca3234592835519010e1602c846886f3177432941ef85262fe41908b0683bb2c2c6058321182501760f781dd198a0c9402e43778c1a100a1b4c5f72f6902a6bc880a8857b0af439e43658846494a1b0c65b09050d7e2c685b728ca02321aac82506a909e6b2289aa83ff09e40ff435b8d461a521aac3391009063611a818c863f002ca7a42398406225a0ebc23903ad0c2e199851486131b6c24f43078e0e135a0b2c82502c90c1600591bc85fb002c70042a3af22169a14ec00b05390a7e00582a283cb002c14f416783ca059a17cc9a900010bde00583ea822304441bb408d83760232061c19f01850bc640f86d485db0034bf042eb89662f3215ac24f0b590a3e0d8868c80d7002c0354289a09e0b9c9ab427585c20b8c81a426fadca13a407240a7814e5c4a096c13d025909562f1898484a7494486482e71ff9092e0c4962a847f118c224859308d107ae0f58fde842f23c438984192c5506d637e81b4801b0034a91800d0d42085a116c01702e2516c0c5421b833e1d8210bc837281a003400080a5001a553441b940d154a031c05991f30b1a5c2a095c12b035a0c2a106c261044e0826130835d04c907fec2186de825b0064096837083df0e1458641e79cce55a4a1f417d83ce05f48a182c3255905f60be82c32546106494e41e783ce0bc4161929b08364a820f3c17d084a107c161929883cb18540f381eb1b89077619a831f167d059e0b3861483a748c42139222839708ec8b781f303ca25b420c9196831f1a0c03f412d842e0ad41b7410f831e2d42082c55b0a5d034603285390ab60384299407f80fe089a05dcb3304c1006e3da9746801b540c17c810f07ce006c05d800d0496589c41b9541303608bca84978301a2))))) (q (q (q (ReplayFast.packedGroup 6 0xe2400981fd1182019435383930a4a149c2a683a32eba5eac0528d67021e09dc41d84b70289043ea78861301660294b9983490626043c157969d0ae60ed21d1c0132eb2096c03a945b06910e4eb6f958087235b7cb9c4389af0e004c0fe80a5135a5ccc6b3943d018e5d641a4834f01665eac5ab853887071114a61810486f300bc05e874686d70afc00284291c910d96312966286bf02f4047847e869f5bdc3a440bf817e59aa1a5c34b02f502fea6680be85034af4213929e817f0a0403085d1017d087e10f917330050556b3b840a82a7054c0aa8f1a869b169403fc179291a01fa1a5c0ff01aa05e2151d595283659aa140d4cd00c20a8cbcd8280803f473c5b8801f06910cbe0dd8614821f0cbc07f855f01ae0c4a060c4091716043a05ec0bd01810ba640582e8868b253c6e742cd859a31ca197c0151b2508468268f1704223fb2194c55f0625008615c8020863b0d6430085f726d50c6e2a88412862f2cec5a38b55021a2d4a188c4a92e7617fa187c2b92e7660ca0a3c1470cc50b361668c74838f203c40a8817038d0c1e15f832f00090be6bf78ca485130a2418d833318a50bae175832d062e3352175ccc5063a341a169c7412ea90b2e2ce85548577002c00d42a195de0c845c7428390420a0a144cb17063a2c9a13cd5b72cd9094e3049648849b17f450281b8802f2ef400b4243a5963dc211fc061047d07c60f89288841f083c231423faeae1044b868629062108e666d8bb305f632f2118c1a3193507de17192c083e34bec16890f883bb02dc60f41d987de43c20e5c65b08f9005e00b8ce90712346a0e1c8a710c9062e82284212071062623484630ad227220b4c5c109ee16fa0a3c429228d048e939911e80a70a84872402185960b4a00bcbbd178d004e006801700260f140918020802f004c0108a1500ae390471d84210832392417c82be8027008450a8053007e05840108017043a004a0a1c4590b7d01761b292688027005c006978700ba07743c1877700422854006801300cd01760108a15002e015c006805d2c1a004c92b405d80422854a12801710665e1c02b877b00ba50841f28753133901760108a15001a004c02e4123942a004e052801280bb008450a805724ad005e010818b2ff2062c0108a15284a014c02b80c5002e57e4a1e945d279e516c0b4805d03160084a2d803f28ba117450a942502d20624006865900ae5914bb781230396051a02ec34b00ba162c2b381428313008450a8057001a06220c5c021014a003432c8021142a015c01f8013038611642df8809031609e4187418b804200fc0e18459142a591402985bf1012062c1a641c38042285402b800d0026062632c925682fb04f42f441778d9649f20abc3c917ba5712054c0a91f75051e0058b7f22ba2fca0a2d4651035048e005946f1649029e8189101059e4a32033c1c3218a3fe41739234806f0b8401b405d878a0e7c0a34037859e485a010d7331ace0084021806680632304b7084368043029c010824d024600340539459006e00c406380b300420174234806b2eb20f140be84490ad250ec32c4021814e031c0599459024600dc023800b004200c402e81450db258340fb8bf506662c120a2c031014e516409180c7016601745ad9759006e011c00580210866003418a8177160a2fac5f98be308ea2314048890710c60514b9b81570d9a5ed47d241778246029ca2c8037018e02ccbac80212dea58e4a85942105fe17442ed85dd02ee08fc07e872b2d9105f63378673287618ca091c0a70062031c0599759096e19aa01bc0a72eb20084923800d006e0774bc192650836494a01bc123014e031c05994590042491c018926924d617ec7ac8037219e0bbc02e817d0f8621648db89671cee18f4949417d9eb20bbc02e967b0f8646da091c0a72eb25164b998021248e00c4219800d219e1144301812303ba495c93390cf1eb25a8cba2900302ea45bc0a89293170a22a45c04123aeb210b409140a7846205f40f881d9014e008423482390eee0bac0c44239848607c20bec1f10462359cb99891d02fa07640108777074606220bec00d014e07c41188605123a076418a8047002e19542ee862302fa05fc15d423183e2029c0108d672e662474023823b07460b6c82d41f18042003411881f1047219646b39733123a1ddc1d1824a83e3029c023802103e24b6c966841b25e508c605380470db20d3c1a282310ef65ccc48e823b0792011c010910f07460b9c82d4231881a029e01080a7123a5ccc72083a30225029e01090cf24520d3c1a2891d08625ccc118877924da57e400b80a700b108c6010891d24520d3cb9981230042433c720877b24da0e8c02cc2e7200500864d38021001a19641dc95f900625d642c28448804301649e79759046200c400682530512008423442eb808e00344618f7301ae09941c9428983b200c422893ee84a708c402380590db108c6bac823104a607645fd925684a701640e94231a87a08c4bc3800d083d08c61188243af0e0762118c059245a109491140cfa18a3fe4167921480bb098433b88b280b300c406783c52e7e57e400b80db0086090c118805d078a2474b9996f706961554a2e883b0e9a083c2288058845b08b43964243a8fe033a118d43d019d08b6b9d86f6841f19bc11841f1af0e0d3a0f7c229072107ae3bd8330819f) (ReplayFast.packedGroup 6 0x2ce2061c00d02460ef40ab8b7d17be352466c80c282af20843e34123a95a2f1468c92791a2100b6006967d005a267c3e3881f10423412016c863124a049c5b38b5d2a4e2cfa015c17f0056184c01687ea805700ac07287010e5d038e01080c701665d64bc180010026080c100806300ca078c0068721005e048c00687210ffe17bc06380b3123a5d649e79503070a1814c0181ff0c3e055c10f85330a9a038c1848b45042d055e06380b303fe5d641c29503123a5ccc0ab822b279e11842ce858d04de15545a2824682af0e140ab84610b3a53420abc451089216ec25085548247008406380b30026018c006872105665d642f780012e660a14091826104ba055c115c4510b7e201c239415788c21674b674123818e02ccbac800d2a061f241c24021812e004c10193cf001a008429c80190e4220cc2df80a52a065f42010c2b30026080c9e782e9014a540c01081232fa20c12091c021014a0acc0ab978702421ddc2d28013018a018c04384590456540c10094c104064f3c006858d075603f40e0812317ba5f444ea41578026031403180870042116411580a52a06080c100815700560acca6093cf00ca0034bc983e10b3a163418483ab01fa211a1d5c3ad07550f8606280870b4215d40b6855503821592010c0a52a06004c1018201018a055c15993cf001a16fc403880d10661b04a0287ff29920082184c60712510ba6052800d2a061f2422e93ef0bdd0ace0098201035e10c417480c5004a018c00682b3079623043ee8bdd01c2205440588110ce203442e083e10e121cbc11742b385d2004c0d78431004a029400696d30566382c1fb83f50bdd0ba600981af0862080403282032eb2000421b8d6728b25d6401281af0c0a575c4b9866d061207fcb4e84670c3e10f4223859d05d1119e336802512e6575c0d7867902590ba62ee864705320ba2123cba516ea091a223c5bf27961e9221ec7d32a6910debac8001009510c603286132ba614e2216c5910b790c0640d8301306506e601a81b8832f064c0cb441faa0651fc1dd441ba8ba0d22209c6750445104663c863918f5103e00683b301d604d21b9ca3105260dca206c45b08b21fc2205c0772b1d05de369817685470a8c9d4431baf165a6418d44098c1a007a200c8f7031f1fecc0a4145828a063a1f7d14b2776093c7d443ed989231a41498c8e87cf609463243e58d9a07921f1c6d319410ece00583b317210f5600683d487af0cdc63441358016003409a43ad80160eb21eac00b00d6317c63c88c1052631020bcc5af02f10f062fe953b1cb50ee65a594ec876760b45cd43adb05231e21d5cc7d18be31dc0fc8b9486b30d6440d431b80320c6a1d4c0190ac20f9a1d3c01f04c10e4e2f9839287470e648b185f922c90e662fb85f30be2459a0edc1db21b217c486b43938eaa1c5a1c8cb430e762dca0cbc19701ca02f21c4d1bb21ad0a361468e3280430ecc01040379ff600dc863416382c603e2123d22d1ede43f4975824726110b86867923b05c2400a096c025025a089a13ec0ff2ca209f2004c1ed00110e06aef81d882e3201c0b8417d805605f216ac2d518b50b4e41982d28143028445d42758ce209d21abc1b106ad0dfe0d7858086e70034523422b805608aa1b8c6ad078106f60c981bc86b320242cd41cf835a073a0b0c4bf10f90116022816082e320440b8435184e2075439e42e983b2333495d42e596be03a45a442d985d2611a16bc6ef02f10b561c5837f073233aa038c07107c509f6069853282a7054c8ba427584fa307a0ecc1d905aa09d42238fc084eb0b6416b8fd483b3076413a910505ca3efa0e3c809038d07de0fb8c2f05b20b74886431d996e0c7465c41f7985e07dc87c431d8eb21d6c9dc431b8cf20dc216ac2db05aa0b748244303890211fc35f8416828b051426c84bf20e10af62fb8a0e85474ed43aa93b084b7100486742478c02283a108c48b0f5107ae2a0873702165b6c28e41539fae0b9c848403982a600cc01c8f3082a73f2401a8f1a80e3054c038418f828a4e942639074828b41ec9d384c12769043e03091d30545025606c852c803f007c01ec2030025007e009801f0d4e00f41a1947f0e51007e01e810f0d4e007c2f581eb2b9d007e01e810f0d4e07ac30581fd135a007a01ec10f06b200f41e28343067a495c0ae809528b60f7c1cf983318610256087803d06b20cc404a8f7328b902561e28065003202540c780db004a035c123403d8712096cb9981450ae605141c4825b04ae01940fe81e3021e1a9c11483b506a20cc415e8781063608ec01e81b9110e23a443f8955221e16fc228831d05ce084215ec91d2e660d2418183a706e606c406d41458712096c0318065063607f40878229028a521c1d2816f01662634198823b057a0e043c085be87030e041a442bd8292078c25997b5155a3e1c7c584211f0905161c4825b2e66095c03281fd021e1a9c1da80f92d760dcca8f802b028a204415e83488713043c11d83ed05c6443a0c7c01904ba19b40c7435983fa0d6412b94c086b307f41ac825929810d6608786a704ba084ca87945b01820fb218ed41d20b6109c1d4431b863a0d6489385f322450abe59c829316f9091e1f282472d3909de68a848d1a1d051645e83b501aa034c1818372821f0e440874095812a0642087c38900ae043cb6f831a821f)) (q (ReplayFast.packedGroup 6 0x184b5a846b000d04ce877921f02524af40f985f702664a7c22d8f67089a283c9544133825204c695e8427256904a61008012824f049c22d8f67089a4aa401092bd243e004c0f182bd21dd049e95a8021050104960fe801281bf396c15a88810b925a42054c0df137602a2091c2f9065a0cac59b411f8bfe1412086c2050025042601a963d0371040e8708275103503a60f1801281c737f4ab48d60815f04c40818022815b08d48ea403b825e534a014c00d075a03b409a402395de0424a81800d17362e7c40f802301c602b45c6803b172e042c5ca853b00522e4c05780e92c222dfc31e837081d31ca40744029972a00345cd8023107603a401d8b97005251842e085bf0aaa15dc21983c50e1600a43bd83e928be1e342b4837528f22e644d1848d0ab9008e5c8800d173600ec5cb853f0212038c01d8b9702163744195802281c702b4071800d0765038e05680e31076516ca0f83430219038e5c68b7f0522038a086c0e910760f1401d8029067a042439487d106b103a601d8109172a03a45ce80fd0aaa5df2074c0ad171a00345cd80e907660a4408640e9801a2e6c419803b172e00a4074802107f21e1cc1e8b8f023e0a9c5c98c7f11c5047e5c782a1064a2e44086d61116fd03a618a883300762e5c0848b950a7602b45c680290246541408f885f021a24bc2df8b930aee540c074946082470c540068b9b0302068c5c89611067e2dfc6e88b8f024e070c4ca411f862a00345cd883300762e5c0848b950a7602b45c680292a0a0c644318b9311ae238c2e08c9b080a1e0c5c88b690e062e3a084c0ad171a00ec5cb810b005200345cd810916fe04845ce86391046047c5c988e3080a0fcc19c8327172235345c7411faf3a121cb4a88e0821304240908b9c821300345cd863d00762e5c014833b10460bd41f98b93080a238a056c0ad1722068c01d8b97001a2e6c0848b7f066a0a6c11888d710c6042c29f8124821302b45c881a300762e5c0858029118207340dd8b8f054214fcae39612815b00a441d9813173601f45ce80b728b60a1c3f9941f0376057c1b38b8e80fb5844009403b8076227c5ce403b801a00ec2a48b9b0c7202b4a3f807c815b2e6c411802917220ecc14d8b7f118206ec0e68997171d01f65cd863910460bcc5ca403baa062e7c01d8b9500bf153449e403b8076017c5c8882503460ce41ee88d713161524014870f046e60ac31897e51735017e0868b930052517405c946108a6031a01dc00d173618e401092688053038c02f8b9d0c7200ec03586ab15de01f45c881a3067200a203ec07d007601ac02f8b9d0d561b144b7898b0c72208c57792ff171e152444a88631016609c5bf833b03f60b9c093407d807601ac02f8b9d0d561b144b7898b0c72208c57792ff171e15244058a0b0c7601f201dc05f173a01ac40c880b0d5627a44f2803b021a2e4c35b86c317362e34411863907861704c0d85bf2a0608bc2c68535172a15dc5cf8b990e1e1e4c3ae82f10e6a1ce4399867d0d022e3c43c811712025bdc09481091322261c468886d29fe59d421c80ad04e5042602f8b9d101604345c986b71736606c5ca9503173e1c3c41185c10a6a18e401d86c3171a0f0c35585bf0b1a2e643c9875d0e722e3c577863b0ec601f65bf8339304e2e4202fc819101601f4577810d17261afc2e0889f024216fc05c95030b0a042429a8b97172a15dc5cf8b9908fe042c246840500be1464094892312625212086c48701c501f6010880b00fa4a94086807d95de01f435d8b9300d62064408880b0aa2154c5cb8bc1024501f603e86bf1726202c40c8811036e2bbc035811f0aa2154c5cb81239ba203f43f0411f90164a94086caef172a1514086407d80fa154c577806b1ba203f4801407d95de202c40a89e70f0a01f46e880fd172a1514839410d80d6374407e900681d303a45cf4109901616fc01085a3173e10fc5cc844b0aee04845ca8aef0a8a11e408483311266154448f8b97091a1372084c121172a112c2d18331173e15445cb80e9886610fc5cc87932b05038e0068b9a81871394b2840ab80425d6437f9580805b095cb4c402b875a04d407683b28043004c101820100ca0acc0109759018e359c00097830166038cbc388330eda00ac1078384805700344198d672f0e1544090975929824f3c06386470c9a1db42c2831128ce540c2df85770eee14d448e817f01565ccc33d8bd90f920bb412e868f06ea1e3401580e72dae03ec0be802d01860424413810d023e04cc0918b0315f22bec57e80e915e904ce5ae8b6105ca2d92091c48708ee53bc598411f967a2cac579848729dd043619081a30472068c1de85b30216047c42f8861109625fc65f8157176d04260868109062d043667a8d0108ee3312084c109175e330c6638c93033e09aa084c10d0212339423b8ce2821b33e423b8d0a821316c4099810d0212067c5e140c3801a17140d98295001a030c09141b3801a2d345b98b77021a2d0a091c3210346551467040c3801a0f4c1e880c3064233045da82fb19c1030e0068b4d16fa0bec57f402da98200340d9802d0186267c4d28863124a2374093831702460e445b9848d16ed048e651829315e1030e00680c310c6049c18b8157055d030e46b89330186048c18b812710be24840ff881f0f8d07fe13b86568247328c14981570346) (q (ReplayFast.packedGroup 6 0x9040a18615078e06541e583c504d230ec61e825706f60df401181791891095e0108e80848337141208d6a829f053c6cb4247a87e377211cc02104710906301929284730afc724800b04723aac73182411b363be46f880e9155a1324002816d058639d2120cdf11e0e08e475582d11cc508e66f88db504723c1c75a82cf1cc508e66f882e71b6908de0a181c0846b3c2c1738db8846708cc32686470b520ea2119c5a910521fb42a9839c844740dc821903f097a2ab20ffc2792ced071e0e3810481e75d2c079414f829e38ca015c00d0055049e2178312801f3eec0d2840309e64024b4090050966593c0648067007a5a9c8058fd701d2185c0078f11089e116c80081612019003e7eb86170c021bc4093900d089a40040078665005a3f9a093c7b91cb6093c4419433024e400a0ecd6810ba259920c8c143032101ee0cd807a807715ec01d4171828628e20adc1430bd9055e2099518827b204c0b8402d801a00b206dc4ad070502ee01f835e8143006416b409f801a0994016825c8133224c111408d873e02ea016c08d04b25d64010802d127a1a94201823300c2036a046c02d0cda07745dd407f82b659ac471402d805a02dca789503005a02dc1e5808d035e5a6430691ef018e004c21888330b6e229404f813d01c250140ce850d043e1552016c43b011a00b412b807f08ae007ca1481d880ff004caec80652e66095c016866d00fe170cb5d822701120dba03fc07f04ae02340ec407f8812007c20181210812007c201807f100e606a03fd5d90cda004c031825700ca5ccc03f836f051e106a03fc013035e089c012843080e301c412f8022805b53aca6280a12bb219b42d0807f005a183404c40a181425764336969f069a02660ab89730b4a02640ff4157abb2164447c958a814319b400a80412bae0284113408d846a023440385bf0042004ca81860b046a07f404686f902ae1be4a3d95ce846b182ca819699004208cc096d6472c9e24f206dc0210661023630580db06fe0234a8188332b9d036e30595032d3253cc2ee88b70026182ca8188cb0cda5a6403281af025a036a119c01f021907460e88427063d08ae010827a815b02b4880421f8516247210bc5c306ad082e81b8427208907a60f491470bea44720f4c5f70c064d4a064d07b0192087c82c40c9804203220bfd675283205fa064d08d20f603242159086819342340648f1f08b6423c83d86cb03d208ac22c908920de010c10b84030ba2176421090672cca420409c8559041508ae83d80570842419a10bc4e320f607a483780c91e3e116484490810ab2010c846842120ce015c10b856f027215b40c997ab10224f9210bd07b211a032478f845b211e1b2c105c20b014a403c0058c8683d303242278f1e81933f54021908d0192078c0f496451fc90326064906f211a3f542fb8a0f201d0326226908f0192112c84440c9a11a3f5410b908d20f61b2c7ea824f0086396c21082b510fe221c44190670b9a198448989112866015c7fa868b085606bc0419087005e032411584030ba2598cb3285112102125c2bc8492845712cc2719081092a11ac244420b8456082c1198f1f20b2403c010908d1faa17dc3718a0f089a41ba105c0210466082c82c4233843e41ea115c021211a085c7ea421f884e0084846421783e6403a107c2c3000d080e4ac8969072502be0bd80ae83ff59b403b8460839b002c14641c3832605d20b6c4fd01fa53ac6764143810e050c275880d0b820f140e183c9069220342a980fd02da16fa0e1c1cd03860f1c1e48380839b021c0a18589039a05ac0a182bf045203a4bd48aac83f7130c5564143901a050a0f2c3c7078a0b541a241c38026008430a81bb03860014b308204838756340e141cd9c1606541e2816b0389070e29a830683730cbc08641b789f603f20d9c1b309f6028c20185d90ba206dc62c80572eba4f1433f82332dee112c28d41b789f6028c20185d300825a7c2d294672b16588c232880b11c632220d9c4fb080617440b780410b7e4fbc404880d0aaa0adc1d7827c82c71514a3541038c0a5e2c0b1865080f701ec081418188fa09d423f41638efa1db412040d581aa058a09fc13f095d05fe01a82352cf505f633094471ced057e0cf81a11635055e27a872c8267021c13241318216067c2bd803b01da24e2022c0452165049e365868a808b008402291fd23da109c8fc40d38c0e5a82022d1f9004247f402291ff2c9e10ac8fd4045a36a011417191de808b42cc02282e71fdd0116859804501a6002c859816b1e92180400981e32f69034e0a490b3008b010c17382d11fde5aec8e24009809213ecac4400780424af495a815700124a7c0218006801300840984007a1de001c8bd8021257a07a42fb92b51cd210ac95c921f0016049c95f80092f6e396c80f8f672abe034c0224009a56a008495e8c5921de001c1028127257e487c369800b22f6185c0f485f710fe220c4408955111622bca19884100120a7ca20864123960f349548751035e020c1a4842f065104a6217830c800f004c09492bd256a001c954813302af1084953413383fa04a495e921f02664afc366805521de07cc2fb800b035a39a431684170e1a59ac05f82670106079445688812d725edc7b38191203d001e09992bf21de487c09492bd03e6002ca20842112ba259c95393ff1112) (ReplayFast.packedGroup 6 0x56ca7d85a503be19fca62834b002a58bc0a1817482b703f414240f580260084a40867b001a017c07a841f03ae48845a58386819f002c00980212902018c0c280b1012e03140ad8245019d0a3e07e802107760a3a0bac5bf02ea201c1ab972683bf03140ef85550ae90a3e00681d7016a0ee438e4285ae9a006c023416982d203f2122c539018a0902107c20f004e4b42107d2f300420912013c043004e07ce49e93f083cb162c0f241d997a203f405a41b3b00e311a0bbc8cf1cb505560bb927a828b5624166413985ba083a079d5e502a9022ea6b8fa9006a0fbc9dc96b5110650cc9dd86cd0bfa50e4904808b01a75d64025408ba9ae3ea401a83ef27725ad49dd888328665d8c9ca9607110e215c22593b501a6022c4cd80c8811715249d7808b036603f2069d3bb1f524ed41f780352772535cb5a86cd110e220c15a94330cc21a2c90487bf2662034c06480f3028a254480c40d387de4eec7d493b529ae00d49dc96b50d9a220ca19868b2c0e1b8c23480d30a8615fc9d781b315fd034ea6b808b27764ee436680d281174ee425984fb01160c72069c6e316d5022e93693bb0d9a3ea472d800b006a034c9d7801303fa468c30b808b0a7a152409c80c902f314042dd41399f524eec72d887f1226221c936800b006a03cc9da84e7274e033424985cd056903ce42b885d02a203ca069c88710ae13ec27980c90016266c9da408b83e617dc0bc4033806605441424047a05200847fc80470116408a023cff900160fec069841903c6011c81240d3a04610942138419205a40c4812862111be034c7df88471559022e074903100265204045903308b600b47898feb28223efa045c01300c6003402190290da6002c2158421205a40940ec902b0116116422780a5205e04e48138559190d022e2109025085640b4b2780c90026018c789808b08061744bac8414811710ac81684f3205e022c4b388891cb63efa069c00d01a50a3607e80c882170ccc67e40f7a7661eec9da40a18216570a04ed56b003202740bd80f701410a2e01694e8850f1b4c3678fb28117002c4fc406d80da022a104c3b504120eea142c8bf109e592a140d24905d5066e16d819a826f1f6c3f285be802b005409b406781960bfc03341018202002c1b942798ebe02fa0f2c7951012079213bc4b32cb5079640381e484e71544419885280df24ec2c1406d80da01bc022426f891633ca135c02f094a0aaa134c38d0716008a12cc35d04b1097e79c815122c109763a5825d01920b3c003425d85a221a2081c25d21c10016002810284bb0014449411f800a047a12cc0050601095e002835284a300141884249800a0c3a123c005069d09060028bdc83bf00140ef4239800a0eda068c00501a108de00285ce846b0014269422d800a2412111c0050ded088600296f681c30014070420b800a1ba2103c005280907b6002881a833b00140ce41e5aba2126496141cd8dde1eca0e0cb270c722c920dcc4f92a91066e16e80c8833300144498226832b00141ad418b8492062a0c6c1a30551062e011818186460f5a0bccea70c8105ce0c8801282cf153c3a095d082af57d4a6c830a829f0014116414382ae59b2099c4cf09a20322084d5e50f86060205ac0b5014a027c05ad03d1ff602d40068109208e002c3678021208a17c421590410026593c0f181431e2a053c22581332075053e0648109208e410c3f8975282870324084904708b21034ba99042821340f4084845d1e2a053c81b8ffb08a240ec2139045083240e4bc18143008d053e22b81088287078c235814b1f8104ce5078fc082130424306903d089a16ec201854d00420ac40c54109801a40f481b8ffb0016082c2128419208240e44ba88df03c6088c7e040b58042082a027c0eb009d02ae02496ba8133001404c404f86564082002c04f000a2034b37404f800a100c2ea80432d3e591c0cc8813078e066c40683c9078a02ac02787e9057202d40f240ab814a359a027c00508b2359a026c1b3036d00160998615000a18c40a74005800a04cc31883c9078a050c1a4968b01560daa002c14302ce0f2c1e3804d2cee04cc30a81ed00160afc2fa83c9078a00b41a48751085200143bd804f1b0e37d47658109155a08d40a494291df9013e099861503da002c30b82bf0bea1b34320895b12ae2224a1982f7048d0136026804f02660afc1e483c5069210a420e80051bb202ae3bd80aa809b013c1e483c5069218540998617057e0bdc4408841110622bc43f888b009e05cc0f685f507960f143a88429083a190400286d10ef60e9c09a80ab0c2a387475c82692c020b8c14e804d2a65013e0b981330c2a07b431881bb040a38546b78dc9008e09a40274173862a059a027c18d009e39ba0b3c1330c6206e20a7c1bb021904ce0b981330042388c0a18d8307960f1cb3b8ec701d237c4b4b8a0e8287021c11b413382e608e415f83c7079638cc70896771c7a04ccaa58e0b0442392c6b5865d0bf609441e383c501d2371408483c1072a0cda099c1330286053c00f8264829f38cc0998e2f1d560b047164133829e007c09981c0829f08a40b3814f0381059e1e583c72cee38f415f81c11b8a059c301810882e705e410382390c2a0f1c0ca83cb078a07040e6808702e60974011814f04d230ec61e837b04ad05e61038239057e050c07481cd04ba)))) (q (q (ReplayFast.packedGroup 6 0x53ac011882d00f60c5403583cd03420ec43cf81ed028615dc2cf858f18f2321c078850310d61e6c49788d507b232143fa8c8d00761d046404143879a01ec1a4806b046a58620a0cc8f00fa2c9203dcb2502724f3c6328c510642013c9e78c650642008c0a08c810a9a083c2a48c8d04e61c7c03d8c8e82834f3c63283210a7e083c2a98c8d0d0e568a09ccb25026f53ac03e8c8e820b008ca758c8e817707c405d97ae800f097400382dd0209028601d87fb014102569d7914305c64ca2049c16b0032024c0b94025804a025208ac5d327e1037e16480de819f1f5c06740a18a76028207ac1150301037606e80f4826b0174009413180e204d208ec54d03c904660d4817c81c708f407141138a7604c2014c07100510446038840e820f13ec1bb4105858e0b7c7de4103808e44041739310800f032400382c504b903d629486eb2df903be2ce846481db231c020821681d70144a0f40df824203f205ec00b07d902d63a8800b016a31a205dc13903e1029e1f18154813b075c1dd800081035894040819c80fb023403e80a70016027405a800d01be02ec2a680bd00fa02d4388881d0016006c62f8c6501de219a06fc0b50e222074005807d00360274035873703d609b4202840711c6317205ec87502ae104205dcc8118c218e443a40a780fa027404680b5014e16ea05ac07d0f5a003400a40a780161eb438880a70e521694057d74d0519029e40e85770b42162c011821b04c6318a04ec07d00161eb429a98050a920034bc780158016323463380152f4101f6419946700f7002c01180eb0736004c3d6961110660eec0b480b480e3540c00ac08d002601ac14588c103760054038807b001613c47048125004200349eb8c65191e32341c7818680f701c403588c100260034bc8800b00fa008409285390382004c03580b709e25e44005807b04820a24053408d80a24f3a03ec00b00e22c9c594801500d653a410c81be80e3004c03580b70516048403880c680f7081c29c4071ac22028c147401580d6004c278800b002a314cb088c4b00e20cac58b4071801601ac00984f1001a3144460828b00f50056035801309e22304145807d0ea2002c144812500e2041c00a407d801601ac00984f1001a314458b88c105165a6c03dc021024a4f5a039c6830ab60672038c00b001a314401081250c724c3a028c00d00a2004c19e8065014a5b7c4d694f1013e5ccca2c8125073e0f7ca1e945d28fe12dc124807108ae007a038c09f073e02ccb0a8b7b04c2023430980f50471014603e80511076516ca3f950328ce51742e096cf2e9a33b406495552a3501460098051005a06bc114834300e20474063891d07be040c03d827500ca50f4a9c8169045e0964290811a80e30d0c02881af0452031403b812500c60194b8e8141033a50f4a2e821f0595019e033815280a300f402893dd00160164bfc81d080bb06c406f405180160164a2e845d08ae046421383888003017449e805100ba0004038800d0a9a154cac083b90742002cab88c8d19022c941aa945b18c9014602e80192eb201cc04e80ed07fe010c22784590cb60144057850b0946126c05e8302815f113c0288815008613bc1cb80af01ae0d9405d40ed813a01ccbac805d0032138c1ff83970026037e04b8244813b5d64227946080e75d64038805d00860064b27958d288a183c27f844f00a2027413f9663015e205403940af812e0412039c01900e60de408281c702221fbc5b840a98bfa037a038c07108b6027a038c45708b6183402e80a92c9e13ec038947f2a065a64055c2d9016a0a2c0bd840f015d01c6055800108ae116c02e80a909f65f940359739044a01c2055c0a92c9e115c30680ab0d6e0b62055c44d28c102a649e805c80e305ec038409d839611fc37d86fd032d017602e9647013a002c054409d80ba010cb4f9643001a02d400c80130772018cab88c79164a03b40e6802280bb03f400985a5003219fcb11405980ba0164936964702e10176867805d00b249b40b8860f20060b841679219026e0484b6e4059a19e016402ec171013a116c0b880ab24320124010811324ca017402b958706ad02ae0b890cf05a2050a04ec1750fee044c932802124d205d4936875524d605c4074815b219e0644277850124c6499c37896551306222472d84231eb2494c02b80ab128e02720c8c171009256220bad58d02e30084089827a82b70084089827b0226499413b92630972050eac6926c8227044c0a180e902b605c412d877b248e433c80182e1059e486437e813728da2dc4556822905de5eb41a3417182b6491c0a18113200612cc26d926d0ef615540a18113200600f40ad9247098a498c28f925682b7044c80190cf2c9e0faa0a1c1432c9e49b4089900305be48a20a1c1132006491c0a1815a822705c4020802102261fe44fe87f682e3010401081132b121fda089c16d0372044a0adc3fb0227044c009810d2902495c3168061278a056cb99822082b705c40c84113822648a20a1d0cf007a0b6c914411f8c5a043208cc45d06d903d607e8119023d033e1118194809f5d3407e8046802b19ec010801300ca003400a9611019e050c01181d7077603d496286cd164a319464781d9009e208407c81f5022214fc64041438592005207ac1d706c500569e780150cf6033a00ac01300425204031806501ea) (q (ReplayFast.packedGroup 6 0x18e40434029805203bc02c80eb002a010402a81ad00d618b4aca975d06f2035c03885e48053016400580f1004603bc0579355000a03ac8278103020a04c44cc9351002a56542a78028820b002c9aa800500364b32081c0ef015e4d5400293ce81e303bc07594fb00c20052077c013040203ae0108013015e4d540028204815f19ec02c93530dc602ba05ec00d00e202f206ec6cb1ec10336002826081931a0c0e740c18c1e593c0f940a1876a0302037c0050219011e2f085dd01ba0282022c005020e01bc023806f05ce041c02280cd00de041c064860d2d02001407582db260103ae08380c908ae001407582db261903ae08380c90c1a100c25980050066002c0cd923480df0114083860d2d02100c25980cd08ae116c07591610192454c12f806e81d711343068403004212ccb40810708ae03ac7e78fc91f963f44378855901de23fc422848f0a220ac42108fc481df041c22b8fcf0c1a5a047e585592cbe00b47dc40eb88ae001407582df21fd03ae306840309665a04002815105be01bc87d40cd88b600140668f271e1e0b7c79c40cd88b60014066819b1ee9033600282e7008f066c0234045820e113422d80451f3a3cbc1738f18808b041c2268021005a001407580cd008903ae87b8fc705be44fa066c0052822066c0814089832602242b84033819a00ca069c25504c1034607e871d008d001600680048183030400040c3834a06ac87240b59f52144c79840ab8266327200fcfc91e3641dca088ff0800b540c002845708ba007cbc580210185001605a950300a200b400985bf1012201c40580050c1a116c032802103fa100c48e80c72e66017c123862f01561a5c04f81bd076902ae00285bb0c1a116cb99964f0dc202d4a818051005a0eec18d818b015500162df880b0b76540c00f978b000a034422a94612eba0052068c5bb2a06007c002978b01875d64b99822d002902d600980a328ce15d42d2880713c6019408380c32eb2031cb9980b308e5012e0e4825a805f4eec7d4914b13ea4e52015ce290709005692b8013001a00bc0528071002a58440154015a4ae00bc052800b002a1b649e7801a805f0cc4068802f2a06516406984610b3a16942db80eb005a004c031800d016a1b6410280ef03c2012c10a40ef8c16053a05ad257001600341988535062a049400a83a700460f5405e813128d602d2069c0d124ae1144a2e93ef002a012c30e402f81a22474b99801300c6019492b83312bca238c05c8c2b29f6110c0ae806b003e1a94a40879706c200bca0781b481a3034c5ad823b0026078c92b800b001a0344130804f050e1b3c94997fe81a308ec0f483bf2526165a025c013279e019436c9257018e5d64102948101660754138804b0e7a0aea025c00b0096098400d4015802a00eea798070802b00340288015003e00ae098950300fa02f200ac00b0662004c11d815d11c603c401d88c500a204c407483150a6a2ab425980d12a06519c05e801501de00ac40e886681e3029402583a681df02f4387801481a30cc42aa801302ba00344048807105a16dc41d806511c6018c0688469018e118400f80b30cd6179c13540d1818a025c052810101a101be0668559117e01ba073d14b0116016205bd3b900b202be366800b0075021e0058c6703660f3c04340a1833a038409f40878d5e21da03dc4352d05013e027950300f5013e592804f190200ec1648c8d2a6254e4632407b991e2c940278c810076008c03d8c6507ce54c464680870b0a321a043c82100762c940cf83db11aa25fc46d88d110e2235c492804f190204bc2be8183014233cc0ac870b18f2122c07384ba80f712dc643807b28fe31e203dcb25009e32043c98112809f2c94046804f00f616840a6407b98ca013ca758c8f18f20e3c02794eb191e20840d1803b07b6235c46a898b12fe01ec04380af191a20cc2168c870e2a1332057c33911ee151c0c7408780f6013ca758c8f104200ec0d183db11aa25fc46b898b0a6a15446468339080101ee02794eb191e208401d81a307b6234c43688d7131629242bc8c8702765bb444f8c6f191a0ce42a3870f302a1d8c0b287fb0e661cd46288283022e17c40ce811912e202dc622404f8046067ca818c8f009e31941f3807b18a20c84043816318f1021e078803b2aae236c46881f90afa54fca8080870cf610cc077407baa06323c011803b009e3194aab88db11a2045c0578c8d020a153c0b3807a820b540c02783e707760762057d503191e008c0278c65067230fc63c854d023a506c1088c86809f540c6478023279e013c19f8c8d0e22086c6438d230e5202ba027d3cf18a204140278c8c820b540c647802313de086c63c80f1823a321a027c343009d01eea0d826f190d013e0748bf2807701ac009803b009e0cf45928c6500f632043a6813904d2050441681ed0f3e0ec451e81d880f7004c01d804f067a319459281a300f6323439b85410209013e03d8c8d279e319409881a301e2013c6408737020b0a5c3b28104809f01ec64693cf18ca0cb4078820f0262153409b804e81e34f3c098807b191a15042a38c8100be31e203dc01300762c941a09611113e320429f8c65065601f41078c8f0aa653ac027403b80260504a75803b28b6319403d8b2504d2076438f823280f700eca2d834900f500ee03d803b00a2319201dc3750282) (ReplayFast.packedGroup 6 0x3db436b867b00324a4c3e191d0804f00340e080030462235c43181a30c7210ac243818d2a0a31c462980751905009600981e328b2008400692f722023dc4012804f090e00a401385bb0b3a6012014c0352c9e001c988930f0bf25fcc94992ed0f864752012cf71015a00b4121401f855a00b40584017854a0baa005c00508d1001e00981e30049000e01d8003000e027c0058007011a000c00b8b7b2eb200760098065001a227c09088332a060b242c280df04a2082408d4017800e000c009806300ca5ccc0108005005a01bc0149481010a005c03f400b800e004c0328021003e5204019800b00de113401480150886005cb35400b8066007c005800300260574003808d00c624740108039002a11a401e84430882047cb318205041a007201ec4150b1a176c0408448807300840099481123a0034225820504c2026cb3b86770a720e941ae977501a20ffc095966b11c659b4a7884a1011100ce00f800b0006004c0ae808d001a518401484650b3a1694bba80d080530084074806f00c2005422b85bb004b593c022401f8006004c003808d00ca2474002812504c2004600280092cee47cc232859d022a0662005c00301d2001c0468001123a008436986cf090e002c0028125050e0984048814b274259dc004c35d06920c4c44d88090011002e0038001090e1b4c001802101d2002c9eb8f71005a4754880929302fe1a6422692ec8017001c00084870006023409182932eb2042c5a74009845e1702003c08d026201f4a8180bc800702940468131018a0084080800b001a013c035801300fa017404b94f9017a05cc08887af000a081406780068003029401280e9000200a411480430042000c22b8005005a5a7c226801f0966004400482db25ed00261148025005200040018457000a11340748021005a007c021969f0966004401c80092d6900467989145227200cc8a094450495002601280e9004200040148003005a007c226800508ae00e4114887f110e4ffc42b806d1f463e647b68f4b2cbe15647cf944505be3ea2001c021004a00a407480010452000c7d39149276e41e41b485f702a226cc00493b280070084012802901d208a4008844b00063e948a3852b2721000e01280290022112c0008039004208a42f880031e6244e402981e68007009401480110896000401c80e904525ad44419433007a000c7cc403d845200940748001005200e4b5a8883286622bc44388570be20044225800d13660da4036817720d205240d7806900b2004cb99891d0d9a0f9417e853904ce197410680e509ce1c72008c021004a03a4000822908ca004401e8fa3228a41d4a088e5b02ee480c44180690cee22bc02c83e504ce083416792ae807b08a4012800101d200a4010803d00a63cc47e4899b10b2259c42888411372008400885f100860034a1c80130d12141c85a80630b92452c0d787c50c82593c57f8549228500f61148025000203a401480210022119401c96b5110622bc01e801f035e19dc041805900265ccc48e86cd07ca14e4126826701160834237403d8452009400080e90052008400880392d6a221c42b899b00aa09340968fa880233e948a393b1002241da012c0e9002626b4052802107f608a404f8025007a001402881fd074e47cc23480d3010657c4460820d1292049c1a48235046e012455684b32d9e02aa024c147228500f6010810d014a0094017d75900c100961fd8014803343e47b692f925d2093c4d94017800a0d42004c44b272500060048029009203a4ac6800109f60512001d76300b10006ac681f7004a56340028003096614042778001007a013400b91a3233a46848cf919b0eaa17e4378839312f625f4420943300b2002c3668e90802f563400280030a0212cc2778001007a006402c86e3002e4eec07380b7121e05ca00bc04d00e2025430b83990eaa0b8c8a080910de2080c32040038002037cac68049012a000ca81958916ea50f42ba801701f61f6406d4003ab1a094c04a800500061164225800500e21d5431c802e80e34ee4171914680071fc415180030a8615245b7404d800603da012d6ab2b1a07da004c02900120094ac6804d275e5aac04340258a6a00944649618804b14d40bc8535035a01245ba809300e2036401280db021e202422585b8812714d407d807182de16ea004c029001214d446485ba80a7024402c40098052002402980210219014e029958d275d014e01084fb01fa024c002816d01cd002601480e900e21dcc002870b0042012400480c3015e13ec7b980fd01fe05240498207016a43940299147213a45048a483a3228a185c1f884bf0f72058489c80d50aae02ec90388a1216902ee05d966c81ab161c6d440bb88f604241d280f2816b13ec07e8093000a02d416892b2816b1dcc05a82d1255502d605a82d1255d02d638580b5097e1bc401a8e5b049e221412682d112d24ac431c9654815f002438589dc80131dcc00280210092035c004813d275646748a193a3275a17cc0d3861701aa232407c944b0ae24ea40a48fa10f72058401a938f01c648041ae81fe80e300a40388009010f083c16e914280e31c2c05d40558d9a0162020c021002900a600980290042031cbac80630166005420a80610bb601bc1c24029814a016400580f1004603bc0579355000a4b349a98029001a013c038810302be))) (q (ReplayFast.packedGroup 5 0xb74210802f24b5005e006800300420b74941401580420434005800f0026078c00680010452000c0e9827b24ae01841fe84b1002a00b400b842721ae49c40fd9282802f493486492511eae493c3ab86cb015100560dd8279017e03b4033400f814a002a006c00b014a0034010812d021a00bc020400d802601940608021000609ec005800504ca3654234400b801e005c00c800d001605b400d400daa06005c028801303fa0014010800d017256dcbac840b01460eec182804f03ae0ee2005c0192a06003c00b8005002a031c059800b00361dec27a802a8037000c1154019825a003a00ac0a3002e540c02883bb002e000c09a950300a2075c01b400faa06005c00a800f0146014404e400f802a005c0029459018e003c9ee81ef03ba11942e9859d0805003e001801328b2247400a81e30042003c2e983ff01320064bc398052939006600b891d2e66088400a800f07fe031c2e8805b2a06004c0328051013a1694a3382c90386202413e8554801f003402780170006016400a80050042100c2ce893d09f6003c4f18022801f13ec279800f014e054406e8f5e802b006c00a8003002e0164009806300ca01440028021001a007cb99801927ba013c06380b301720d5c0c495030b4a07141b7802301ea487200fc01300ca0314051820a80370084001804a803309540ee80c6802b002c062801300ca53e410580190016005c002845f018a004c03180210a1a143c070808f0bc2599400a4019801604d406294f90006095c065400b8016005e0098021002e0434031802105a620ccbc39595002a0874b27945903c1005e001805900320084006801f002a015cac0975d047e176ca81805f2f160a64012846908c60e142d2803d088a149c294801b279e005a012d5030532008400a80570006031401f80a304ae4f3c0e980470501007e05c80190042005400d9759002600fc03c9481279e091400f840b04f204a45a2401f817256cc0398c0e80370064010800303a500660128007003e5164a8193cf0032006c04e81ef0b4a1192012d503279e15d404e401fa79e00840099481021a116c00c8043001a0094013804f18060c7c87581d5003d009e22d802100064a04009948100b203142438135012e1164227921b02e614e493d925f2016038493884c100f500969e78021021a000c02c80c508b6108401286cb24b204d404b844f00c2242413c4025801a5dd400c401f818a004c03b80c92cad00660018021001a006422d80c524660164918810d0d96013c2108185244a01dc227890900c100660068013279e009400f804f0c7218d4a2c81e3000600340e08c67188e068c357802721f2) (q (ReplayFast.packedGroup 3 0x2c00080cd03fa00140468227000e0282001c00d001e004c0058001019a07f4002809f011a000c0188226800f5b8446040038016003c04f83a5036e16ea000c01303c6003c006800b000208a40018021002a001c0ed8017246648c47a990c5246a1b2c01a89b3049a489c225922e802f005400b8007800e115c2dd4017802a0084086801303c6003c006800b000208a400181db002e435c79290db21b21d5c365801912ba25944af93ff1226215c42087cd0c82432c21585cb00c25654869846b0a22147c72990d1219a124c25f844b21a9006636585072882435422590cc802f00340018021021a002c0078001002e) (ReplayFast.packedGroup 2 0x2c0078001000a033400191f304aa020cbac800f0709000e001800b001e00040028b7b002603340fe809f011a247423295032eb21694a7980a1003a0022001c00f0016000406686770106112c00180010896003c4f1801300160334041867703fa027c0468065123a001c10993ef0021001e006800f0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38741 : (runProg 6 (evenMask 217) (s38741,get4 s38741 0) p38741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h68 h72 h76 h82 h88 h90 h100 h102 h104 h112
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u72 Z793 72) 79) 112)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s38741 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3242 63),(R Z7087 u88 88),(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),Z4164,(R Z7469 u104 104),(R u68 Z1006 68)⟩,⟨(R u102 Z1757 102),Z5215,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2550 49),Z6246,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3489,Z7162,(R u65 Z238 65)⟩,⟨(R Z1176 u88 88),Z4460,(R Z7564 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5405,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2764,Z6522,Z2764,Z2764⟩⟩,⟨⟨(R Z510 u90 90),Z3668,(R Z7235 u82 82),(R Z510 u90 90)⟩,⟨Z1371,(R Z4919 u76 76),Z7677,Z1371⟩,⟨Z2180,Z5732,Z2180,Z2180⟩,⟨(R u113 Z2953 113),Z6698,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z728 15),Z3848,Z7334,(R u15 Z728 15)⟩,⟨(R u26 Z1506 26),Z5058,Z7786,(R u26 Z1506 26)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6087,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3116,Z6990,Z3116,Z3116⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u63 Z3268 63),Z7107,(R u65 Z26 65)⟩,⟨Z1071,Z4250,(R Z7501 u88 88),Z1071⟩,⟨(R u36 Z1824 36),Z5285,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2623 113),Z6335,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3536,(R Z7183 u82 82),(R u72 Z287 72)⟩,⟨(R Z1206 u8 8),Z4512,(R Z7598 u104 104),(R Z1206 u8 8)⟩,⟨Z2116,Z5459,Z2116,Z2116⟩,⟨(R u102 Z2795 102),Z6563,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z588,Z3716,(R Z7252 u82 82),Z588⟩,⟨Z1400,(R Z4946 u76 76),Z7702,Z1400⟩,⟨Z2218,Z5821,Z2218,Z2218⟩,⟨Z3005,(R Z6901 u82 82),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z761 15),Z3877,(R Z7381 u104 104),(R u15 Z761 15)⟩,⟨Z1529,Z5089,Z7815,Z1529⟩,⟨(R u112 Z2387 112),Z6131,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3162 127),(R Z7017 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3320,Z7123,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1088,Z4294,(R Z7520 u88 88),Z1088⟩,⟨(R u102 Z1900 102),Z5320,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2669,(R (R Z6374 u88 88) u104 104),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z344 79),Z3577,(R Z7201 u82 82),(R u79 Z344 79)⟩,⟨(R u26 Z1289 26),Z4640,(R Z7636 u104 104),(R u26 Z1289 26)⟩,⟨Z2143,Z5595,Z2143,Z2143⟩,⟨(R u127 Z2850 127),Z6610,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z658 79),Z3746,(R (R Z7272 u82 82) u104 104),(R u79 Z658 79)⟩,⟨Z1429,(R Z4986 u76 76),Z7736,Z1429⟩,⟨Z2252,Z5854,Z2252,Z2252⟩,⟨(R u127 Z3050 127),Z6934,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z926,(R Z4070 u76 76),Z7411,Z926⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5141,Z7848,(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R Z6170 u82 82),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨Z3198,(R Z7042 u82 82),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3433,Z7141,(R u65 Z130 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4342,(R Z7545 u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5367,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2707 49),Z6434,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3632,(R Z7217 u82 82),(R u65 Z450 65)⟩,⟨(R u26 Z1305 26),Z4704,Z7656,(R u26 Z1305 26)⟩,⟨Z2163,Z5651,Z2163,Z2163⟩,⟨(R Z2907 u88 88),Z6659,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z702,Z3813,(R Z7289 u82 82),Z702⟩,⟨Z1480,(R Z5031 u76 76),Z7759,Z1480⟩,⟨Z2319,(R Z6034 u82 82),Z2319,Z2319⟩,⟨Z3094,(R Z6957 u88 88),Z3094,Z3094⟩⟩,⟨⟨Z969,Z4122,(R Z7437 u104 104),Z969⟩,⟨(R Z1654 u88 88),Z5192,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2533 113),(R (R Z6206 u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3220,Z7059,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3249 127),(R Z7091 u88 88),(R u1 Z8 1)⟩,⟨Z1025,Z4178,(R Z7473 u104 104),Z1025⟩,⟨(R u36 Z1771 36),Z5236,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2570 113),Z6282,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3496,Z7169,(R (R Z269 u8 8) u38 38)⟩,⟨Z1183,Z4468,(R Z7571 u104 104),Z1183⟩,⟨(R (R (R Z2054 u8 8) u38 38) u48 48),Z5410,(R (R (R Z2054 u8 8) u38 38) u48 48),(R (R (R Z2054 u8 8) u38 38) u48 48)⟩,⟨(R Z2776 u38 38),Z6534,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z518 15),Z3684,(R Z7239 u82 82),(R u15 Z518 15)⟩,⟨Z1381,(R Z4926 u76 76),Z7681,Z1381⟩,⟨Z2184,Z5737,Z2184,Z2184⟩,⟨Z2961,Z6707,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z734 15),Z3859,Z7341,(R u15 Z734 15)⟩,⟨Z1510,Z5070,Z7794,Z1510⟩,⟨(R (R Z2374 u38 38) u48 48),Z6095,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨Z3120,Z6996,Z3120,Z3120⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3291 127),(R Z7111 u104 104),(R u65 Z30 65)⟩,⟨Z1076,Z4262,(R (R Z7505 u88 88) u104 104),Z1076⟩,⟨(R u36 Z1832 36),Z5295,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2634 113),Z6346,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3542,(R (R Z7188 u82 82) u88 88),(R u102 Z293 102)⟩,⟨(R u26 Z1241 26),Z4532,Z7611,(R u26 Z1241 26)⟩,⟨Z2130,Z5489,Z2130,Z2130⟩,⟨Z2801,Z6571,Z2801,Z2801⟩⟩,⟨⟨Z618,Z3722,(R Z7257 u82 82),Z618⟩,⟨(R u26 Z1405 26),(R Z4951 u76 76),(R Z7713 u104 104),(R u26 Z1405 26)⟩,⟨Z2230,Z5829,Z2230,Z2230⟩,⟨(R Z3014 u90 90),(R Z6906 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z3881,Z7391,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1540,Z5099,(R Z7823 u104 104),Z1540⟩,⟨(R u102 Z2391 102),Z6146,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3166 127),(R Z7021 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,Z7127,(R u65 Z70 65)⟩,⟨Z1092,Z4303,(R Z7525 u88 88),Z1092⟩,⟨Z1923,Z5326,Z1923,Z1923⟩,⟨Z2684,(R Z6390 u88 88),Z2684,Z2684⟩⟩,⟨⟨Z406,Z3591,(R (R Z7205 u82 82) u88 88),Z406⟩,⟨(R u26 Z1293 26),Z4656,Z7642,(R u26 Z1293 26)⟩,⟨Z2147,Z5603,Z2147,Z2147⟩,⟨Z2869,Z6619,Z2869,Z2869⟩⟩,⟨⟨Z671,Z3763,(R (R Z7276 u82 82) u104 104),Z671⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z4994 u76 76),Z7743,(R (R Z1443 u76 76) u90 90)⟩,⟨(R u36 Z2262 36),Z5867,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u127 Z3061 127),Z6938,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z940,(R Z4080 u76 76),Z7419,Z940⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5147,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2514 49),(R Z6186 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3202,(R (R Z7046 u82 82) u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z194,Z3439,(R Z7145 u104 104),Z194⟩,⟨Z1130,Z4350,(R (R Z7549 u88 88) u104 104),Z1130⟩,⟨(R (R u102 Z1976 102) u104 104),Z5372,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2731 113),Z6446,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u26 Z465 26),Z3639,(R Z7222 u82 82),(R u26 Z465 26)⟩,⟨(R u26 Z1310 26),Z4728,(R Z7660 u104 104),(R u26 Z1310 26)⟩,⟨Z2168,Z5661,Z2168,Z2168⟩,⟨(R (R Z2911 u88 88) u104 104),Z6671,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z706,Z3823,Z7296,Z706⟩,⟨Z1492,(R Z5037 u76 76),Z7766,Z1492⟩,⟨Z2329,Z6043,Z2329,Z2329⟩,⟨Z3100,Z6971,Z3100,Z3100⟩⟩,⟨⟨Z974,Z4127,Z7442,Z974⟩,⟨Z1659,Z5197,Z1659,Z1659⟩,⟨(R u113 Z2537 113),(R Z6214 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3224,Z7069,Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3254 127),Z7095,(R u1 Z18 1)⟩,⟨Z1048,Z4188,Z7485,Z1048⟩,⟨(R Z1812 u100 100),Z5245,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2593 u82 82),(R Z6294 u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z3505,(R (R Z7174 u82 82) u88 88),(R (R Z273 u8 8) u38 38)⟩,⟨Z1189,Z4484,Z7577,Z1189⟩,⟨Z2105,Z5417,Z2105,Z2105⟩,⟨Z2781,(R Z6542 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z551 79),Z3694,(R Z7243 u82 82),(R u79 Z551 79)⟩,⟨Z1392,(R Z4935 u76 76),Z7686,Z1392⟩,⟨Z2189,Z5744,Z2189,Z2189⟩,⟨(R u26 Z2978 26),(R Z6887 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z747 79),Z3863,Z7356,(R u79 Z747 79)⟩,⟨Z1514,Z5077,(R Z7800 u104 104),Z1514⟩,⟨(R u112 Z2378 112),(R Z6103 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3126 63),Z7004,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3295 127),Z7115,Z35⟩,⟨Z1080,Z4270,(R Z7509 u88 88),Z1080⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5305,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨Z2647,(R Z6355 u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z323 u8 8),Z3559,(R Z7193 u82 82),(R Z323 u8 8)⟩,⟨Z1274,Z4544,(R Z7615 u104 104),Z1274⟩,⟨Z2135,Z5500,Z2135,Z2135⟩,⟨(R u63 Z2826 63),Z6587,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z630 15),Z3735,(R Z7261 u82 82),(R u15 Z630 15)⟩,⟨(R u26 Z1409 26),(R Z4960 u76 76),(R Z7717 u104 104),(R u26 Z1409 26)⟩,⟨(R Z2240 u111 111),Z5836,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3018,(R (R Z6910 u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z3886,(R Z7401 u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1547 u90 90),Z5120,(R Z7827 u104 104),(R Z1547 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6154,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3183,Z7030,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3373,Z7131,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1096,Z4310,(R Z7530 u88 88),Z1096⟩,⟨(R u102 Z1958 102),Z5349,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2694 u100 100),(R Z6399 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z426 1),Z3613,(R (R Z7209 u82 82) u88 88),(R u1 Z426 1)⟩,⟨(R u26 Z1297 26),Z4676,Z7647,(R u26 Z1297 26)⟩,⟨Z2151,Z5633,Z2151,Z2151⟩,⟨Z2877,(R Z6630 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z689,Z3773,(R Z7281 u82 82),Z689⟩,⟨Z1447,(R Z5005 u76 76),(R Z7749 u104 104),Z1447⟩,⟨(R u112 Z2274 112),Z5907,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3071,Z6944,Z3071,Z3071⟩⟩,⟨⟨Z950,(R Z4098 u76 76),(R Z7427 u104 104),Z950⟩,⟨Z1623,Z5175,Z1623,Z1623⟩,⟨(R u113 Z2525 113),(R Z6191 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3210,(R Z7050 u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3456,(R Z7152 u104 104),(R u1 Z213 1)⟩,⟨Z1142,Z4366,(R Z7554 u88 88),Z1142⟩,⟨Z1981,Z5395,Z1981,Z1981⟩,⟨(R u113 Z2739 113),(R Z6466 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u26 Z478 26),Z3652,(R Z7227 u82 82),(R u26 Z478 26)⟩,⟨Z1343,(R Z4906 u76 76),(R Z7667 u104 104),Z1343⟩,⟨Z2172,Z5706,Z2172,Z2172⟩,⟨(R u49 Z2920 49),Z6682,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z717,Z3829,(R Z7315 u88 88),Z717⟩,⟨Z1497,(R Z5042 u76 76),Z7775,Z1497⟩,⟨(R Z2344 u111 111),Z6059,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3107,Z6979,Z3107,Z3107⟩⟩,⟨⟨Z981,Z4138,Z7451,Z981⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5203,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6222 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3228,(R Z7075 u104 104),Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3261 127),(R Z7100 u104 104),(R u65 Z22 65)⟩,⟨Z1063,Z4202,(R (R Z7494 u88 88) u104 104),Z1063⟩,⟨(R u36 Z1819 36),Z5263,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2609 49),Z6310,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3519,(R Z7178 u82 82),(R u102 Z282 102)⟩,⟨Z1197,Z4502,Z7588,Z1197⟩,⟨Z2110,Z5441,Z2110,Z2110⟩,⟨Z2790,Z6555,Z2790,Z2790⟩⟩,⟨⟨(R Z562 u76 76),Z3703,(R Z7247 u82 82),(R Z562 u76 76)⟩,⟨(R u26 Z1396 26),(R Z4940 u76 76),Z7692,(R u26 Z1396 26)⟩,⟨Z2211,Z5751,Z2211,Z2211⟩,⟨Z2992,Z6893,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z752 79),Z3873,Z7369,(R u79 Z752 79)⟩,⟨(R u26 Z1518 26),Z5083,Z7804,(R u26 Z1518 26)⟩,⟨(R u102 Z2383 102),Z6118,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3151 127),(R Z7009 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3299 127),Z7119,(R u1 Z43 1)⟩,⟨Z1084,Z4286,(R Z7513 u88 88),Z1084⟩,⟨(R Z1894 u38 38),Z5314,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2664 36),(R Z6363 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3566,(R Z7197 u82 82),(R u79 (R u72 Z335 72) 79)⟩,⟨(R Z1283 u90 90),Z4552,Z7626,(R Z1283 u90 90)⟩,⟨Z2139,Z5507,Z2139,Z2139⟩,⟨(R u127 Z2841 127),Z6598,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3741,(R (R Z7265 u82 82) u104 104),(R u79 Z647 79)⟩,⟨Z1413,(R Z4965 u76 76),Z7729,Z1413⟩,⟨Z2245,Z5845,Z2245,Z2245⟩,⟨(R u63 Z3025 63),(R Z6916 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z887,(R Z4058 u76 76),(R Z7406 u88 88),Z887⟩,⟨(R Z1551 u90 90),Z5127,(R Z7831 u104 104),(R Z1551 u90 90)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6162,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3194,(R Z7038 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3380,Z7136,(R u65 Z126 65)⟩,⟨Z1112,Z4322,(R Z7537 u88 88),Z1112⟩,⟨(R u102 Z1968 102),Z5360,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2698 u100 100),Z6411,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u65 Z441 65),Z3617,(R (R Z7213 u82 82) u88 88),(R u65 Z441 65)⟩,⟨(R u26 Z1301 26),Z4697,Z7652,(R u26 Z1301 26)⟩,⟨Z2155,Z5640,Z2155,Z2155⟩,⟨Z2884,(R Z6646 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z694,Z3797,(R Z7285 u82 82),Z694⟩,⟨Z1470,(R Z5010 u76 76),Z7754,Z1470⟩,⟨Z2300,Z5943,Z2300,Z2300⟩,⟨Z3087,(R (R Z6952 u88 88) u104 104),Z3087,Z3087⟩⟩,⟨⟨Z964,(R Z4114 u76 76),Z7433,Z964⟩,⟨Z1629,Z5184,Z1629,Z1629⟩,⟨(R u113 Z2529 113),(R Z6198 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3215,Z7055,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3463,(R Z7156 u104 104),(R u65 Z227 65)⟩,⟨Z1167,Z4440,(R Z7559 u88 88),Z1167⟩,⟨Z2015,Z5400,Z2015,Z2015⟩,⟨Z2750,Z6491,Z2750,Z2750⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3661,(R (R Z7231 u82 82) u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1363,(R Z4914 u76 76),(R Z7671 u104 104),Z1363⟩,⟨Z2176,Z5727,Z2176,Z2176⟩,⟨(R u113 Z2943 113),Z6690,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z721 u80 80),Z3842,Z7321,(R Z721 u80 80)⟩,⟨Z1502,(R Z5049 u76 76),(R Z7779 u104 104),Z1502⟩,⟨Z2354,Z6071,Z2354,Z2354⟩,⟨Z3112,Z6983,Z3112,Z3112⟩⟩,⟨⟨(R Z991 u4 4),Z4146,(R Z7461 u104 104),(R Z991 u4 4)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5209,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6230 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3235 63),(R Z7083 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3244 63),(R (R Z7088 u88 88) u104 104),(R u1 Z5 1)⟩,⟨(R u68 Z1016 68),Z4168,(R Z7470 u104 104),(R u68 Z1016 68)⟩,⟨(R Z1762 u100 100),Z5219,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2551 49),Z6250,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3491,Z7163,(R u65 Z239 65)⟩,⟨(R Z1177 u88 88),Z4462,(R Z7565 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5406,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2768,Z6523,Z2768,Z2768⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3670,(R Z7236 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1375,(R Z4920 u76 76),Z7678,Z1375⟩,⟨Z2181,Z5733,Z2181,Z2181⟩,⟨(R u113 Z2955 113),Z6699,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z730 15),Z3849,(R Z7336 u104 104),(R u15 Z730 15)⟩,⟨(R u26 Z1507 26),Z5062,Z7787,(R u26 Z1507 26)⟩,⟨(R (R Z2370 u38 38) u48 48),Z6090,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3117,Z6991,Z3117,Z3117⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3269 63),Z7108,(R u65 Z27 65)⟩,⟨Z1072,Z4252,(R Z7502 u88 88),Z1072⟩,⟨(R u36 Z1826 36),Z5289,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2624 113),Z6338,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z3538,(R Z7184 u82 82),(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1208 u8 8),Z4522,Z7600,(R Z1208 u8 8)⟩,⟨Z2119,Z5461,Z2119,Z2119⟩,⟨(R u102 Z2796 102),Z6566,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z589 u4 4),Z3718,(R Z7254 u82 82),(R Z589 u4 4)⟩,⟨Z1401,(R Z4947 u76 76),Z7703,Z1401⟩,⟨Z2219,Z5822,Z2219,Z2219⟩,⟨Z3008,(R Z6902 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z764 15),Z3878,(R Z7382 u104 104),(R u15 Z764 15)⟩,⟨Z1530,Z5091,(R Z7818 u104 104),Z1530⟩,⟨(R u112 (R u102 Z2388 102) 112),Z6135,(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u127 Z3163 127),(R Z7018 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3322,Z7124,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1089,Z4296,(R Z7521 u88 88),Z1089⟩,⟨(R u102 Z1901 102),Z5321,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2678,(R Z6379 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u79 Z346 79),Z3578,(R (R Z7202 u82 82) u88 88),(R u79 Z346 79)⟩,⟨(R u26 Z1290 26),Z4644,Z7638,(R u26 Z1290 26)⟩,⟨Z2144,Z5600,Z2144,Z2144⟩,⟨(R u127 Z2852 127),Z6611,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z659 79),Z3747,(R (R Z7273 u82 82) u104 104),(R u79 Z659 79)⟩,⟨Z1438,(R Z4988 u76 76),Z7737,Z1438⟩,⟨(R u36 Z2256 36),Z5855,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u127 Z3051 127),Z6935,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z936,(R Z4072 u76 76),Z7412,Z936⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5142,Z7849,(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2509 49),(R Z6174 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3199,(R Z7043 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),Z3434,Z7142,(R u72 (R u68 Z173 68) 72)⟩,⟨(R Z1126 u88 88),Z4344,(R (R Z7546 u88 88) u104 104),(R Z1126 u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5368,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2717 49),Z6438,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3633,(R Z7218 u82 82),(R u65 Z452 65)⟩,⟨(R u26 Z1306 26),Z4706,Z7657,(R u26 Z1306 26)⟩,⟨Z2164,Z5655,Z2164,Z2164⟩,⟨(R (R Z2908 u88 88) u104 104),Z6663,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z703,Z3814,(R Z7290 u82 82),Z703⟩,⟨Z1481,(R Z5033 u76 76),Z7760,Z1481⟩,⟨Z2326,(R Z6035 u82 82),Z2326,Z2326⟩,⟨Z3095,(R Z6958 u88 88),Z3095,Z3095⟩⟩,⟨⟨Z970,Z4124,Z7439,Z970⟩,⟨(R Z1655 u80 80),Z5193,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2534 113),(R (R Z6207 u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3221,Z7062,Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3250 127),(R Z7092 u88 88),(R u1 Z9 1)⟩,⟨Z1044,Z4180,Z7478,Z1044⟩,⟨(R u36 Z1772 36),Z5239,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2572 113),Z6286,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3498,Z7170,(R (R Z270 u8 8) u38 38)⟩,⟨Z1184,Z4470,Z7573,Z1184⟩,⟨Z2083,Z5411,Z2083,Z2083⟩,⟨(R Z2777 u38 38),Z6535,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u15 Z519 15),Z3686,(R Z7240 u82 82),(R u15 Z519 15)⟩,⟨Z1388,(R Z4929 u76 76),Z7683,Z1388⟩,⟨Z2185,Z5738,Z2185,Z2185⟩,⟨Z2965,Z6710,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z735 15),Z3860,Z7342,(R u15 Z735 15)⟩,⟨(R u26 Z1511 26),Z5071,Z7795,(R u26 Z1511 26)⟩,⟨(R u112 Z2375 112),Z6098,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3122,Z6998,Z3122,Z3122⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3292 127),Z7112,(R u65 Z31 65)⟩,⟨Z1077,Z4264,(R Z7506 u88 88),Z1077⟩,⟨(R u36 Z1835 36),Z5296,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2635 113),Z6347,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z300,Z3545,(R Z7190 u82 82),Z300⟩,⟨(R u26 Z1242 26),Z4534,(R Z7612 u104 104),(R u26 Z1242 26)⟩,⟨Z2131,Z5491,Z2131,Z2131⟩,⟨Z2806,(R Z6574 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z619 15),Z3724,(R (R Z7258 u82 82) u104 104),(R u15 Z619 15)⟩,⟨(R u26 Z1406 26),(R Z4953 u76 76),(R Z7714 u104 104),(R u26 Z1406 26)⟩,⟨(R Z2236 u111 111),Z5830,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3015 u90 90),(R Z6907 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z3882,Z7395,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1541,Z5100,(R Z7824 u104 104),Z1541⟩,⟨(R u102 Z2392 102),Z6147,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3175,Z7022,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z88,Z3327,Z7128,Z88⟩,⟨Z1093,Z4304,(R Z7526 u88 88),Z1093⟩,⟨(R u102 Z1955 102),Z5341,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2686,(R Z6394 u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z414 1),Z3593,(R (R Z7206 u82 82) u88 88),(R u1 Z414 1)⟩,⟨(R u26 Z1294 26),Z4664,Z7643,(R u26 Z1294 26)⟩,⟨Z2148,Z5605,Z2148,Z2148⟩,⟨Z2871,Z6622,Z2871,Z2871⟩⟩,⟨⟨Z680,Z3765,(R (R Z7277 u82 82) u104 104),Z680⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4995 u76 76),Z7744,(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2265 u48 48),Z5868,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨(R u127 Z3062 127),(R Z6939 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z941,(R Z4092 u76 76),Z7422,Z941⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5166,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2515 49),(R Z6187 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3203,(R Z7047 u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3451,Z7146,(R u1 Z199 1)⟩,⟨Z1133,Z4358,(R (R Z7550 u88 88) u104 104),Z1133⟩,⟨Z1977,Z5390,Z1977,Z1977⟩,⟨(R u113 Z2732 113),Z6447,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u26 Z471 26),Z3641,(R Z7224 u82 82),(R u26 Z471 26)⟩,⟨(R u26 Z1311 26),Z4730,Z7662,(R u26 Z1311 26)⟩,⟨Z2169,Z5662,Z2169,Z2169⟩,⟨Z2912,Z6674,Z2912,Z2912⟩⟩,⟨⟨Z714,Z3826,(R Z7308 u88 88),Z714⟩,⟨Z1494,(R Z5039 u76 76),Z7767,Z1494⟩,⟨Z2339,(R Z6046 u88 88),Z2339,Z2339⟩,⟨Z3101,Z6973,Z3101,Z3101⟩⟩,⟨⟨Z975,Z4128,Z7443,Z975⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5200,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6215 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3225,Z7070,Z3225,Z3225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3256 127),Z7096,(R u65 Z19 65)⟩,⟨Z1051,Z4190,Z7486,Z1051⟩,⟨(R Z1813 u100 100),Z5260,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2594,Z6298,Z2594,Z2594⟩⟩,⟨⟨(R u72 Z275 72),Z3506,(R Z7175 u82 82),(R u72 Z275 72)⟩,⟨Z1191,Z4488,(R Z7581 u104 104),Z1191⟩,⟨Z2107,Z5432,Z2107,Z2107⟩,⟨(R u102 Z2782 102),Z6546,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z555 79),Z3697,(R Z7244 u82 82),(R u79 Z555 79)⟩,⟨Z1393,(R Z4936 u76 76),Z7687,Z1393⟩,⟨Z2191,Z5745,Z2191,Z2191⟩,⟨(R u26 Z2981 26),Z6889,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z748 79),Z3864,Z7359,(R u79 Z748 79)⟩,⟨Z1515,Z5080,(R Z7801 u104 104),Z1515⟩,⟨(R u102 Z2379 102),Z6106,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3127 63),Z7006,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 (R u112 Z3296 112) 127),Z7116,(R u1 Z40 1)⟩,⟨Z1081,Z4272,(R Z7510 u88 88),Z1081⟩,⟨Z1871,Z5310,Z1871,Z1871⟩,⟨(R u36 Z2655 36),(R Z6358 u88 88),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3561,(R Z7194 u82 82),(R u79 (R u72 Z328 72) 79)⟩,⟨Z1277,Z4546,(R Z7616 u104 104),Z1277⟩,⟨Z2136,Z5501,Z2136,Z2136⟩,⟨(R u127 Z2834 127),Z6591,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z634 15),Z3737,(R Z7262 u82 82),(R u15 Z634 15)⟩,⟨(R u26 Z1410 26),(R Z4961 u76 76),Z7718,(R u26 Z1410 26)⟩,⟨(R Z2241 u111 111),Z5837,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3019 63),(R Z6912 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u26 Z875 26),(R Z4052 u76 76),(R Z7402 u88 88),(R u26 Z875 26)⟩,⟨(R Z1548 u90 90),Z5121,(R Z7828 u104 104),(R Z1548 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6155,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3186,Z7034,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3375,Z7132,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,Z4312,(R (R Z7532 u88 88) u104 104),Z1098⟩,⟨(R u102 Z1959 102),Z5350,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2695,Z6402,Z2695,Z2695⟩⟩,⟨⟨(R u65 Z434 65),Z3614,(R (R Z7210 u82 82) u88 88),(R u65 Z434 65)⟩,⟨(R u26 Z1298 26),Z4684,Z7649,(R u26 Z1298 26)⟩,⟨Z2152,Z5635,Z2152,Z2152⟩,⟨Z2878,(R Z6634 u104 104),Z2878,Z2878⟩⟩,⟨⟨Z690,Z3793,(R Z7282 u82 82),Z690⟩,⟨Z1452,(R Z5006 u76 76),(R Z7751 u104 104),Z1452⟩,⟨(R u112 Z2280 112),Z5915,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3073,(R Z6947 u88 88),Z3073,Z3073⟩⟩,⟨⟨Z951,(R Z4100 u76 76),Z7429,Z951⟩,⟨Z1624,Z5176,Z1624,Z1624⟩,⟨(R u113 Z2526 113),(R Z6194 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3211,(R Z7051 u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3458,(R Z7153 u104 104),(R u65 Z221 65)⟩,⟨Z1153,Z4368,(R Z7556 u88 88),Z1153⟩,⟨Z1989,Z5396,Z1989,Z1989⟩,⟨(R u113 Z2743 113),Z6474,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z481,Z3654,(R Z7228 u82 82),Z481⟩,⟨Z1355,(R Z4908 u76 76),(R Z7668 u104 104),Z1355⟩,⟨Z2173,Z5707,Z2173,Z2173⟩,⟨(R u49 Z2921 49),Z6683,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z718 u80 80),Z3830,(R Z7317 u88 88),(R Z718 u80 80)⟩,⟨Z1499,(R Z5044 u76 76),(R Z7776 u104 104),Z1499⟩,⟨(R Z2345 u111 111),Z6062,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3109,Z6980,Z3109,Z3109⟩⟩,⟨⟨Z983,Z4140,(R Z7454 u104 104),Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5205,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6223 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3229,Z7080,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3263 u111 111) 127),Z7102,(R u65 Z23 65)⟩,⟨Z1064,Z4210,(R Z7498 u88 88),Z1064⟩,⟨(R u36 Z1820 36),Z5265,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2610 49),Z6311,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3527,(R Z7179 u82 82),(R u102 Z283 102)⟩,⟨Z1200,Z4506,(R Z7590 u104 104),Z1200⟩,⟨Z2112,Z5442,Z2112,Z2112⟩,⟨(R u102 Z2791 102),Z6558,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z581,Z3706,(R Z7248 u82 82),Z581⟩,⟨(R u26 Z1397 26),(R Z4941 u76 76),Z7694,(R u26 Z1397 26)⟩,⟨Z2212,Z5752,Z2212,Z2212⟩,⟨Z2994,(R Z6894 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z754 79),Z3874,(R Z7377 u104 104),(R u79 Z754 79)⟩,⟨(R u26 Z1519 26),Z5085,Z7807,(R u26 Z1519 26)⟩,⟨Z2384,Z6122,Z2384,Z2384⟩,⟨(R u127 Z3152 127),Z7011,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R u112 Z3300 112) 127),Z7120,(R u1 Z44 1)⟩,⟨Z1085,Z4288,(R (R Z7515 u88 88) u104 104),Z1085⟩,⟨(R Z1896 u38 38),Z5315,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2665,(R Z6366 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R u79 Z340 79),Z3572,(R Z7198 u82 82),(R u79 Z340 79)⟩,⟨(R Z1285 u90 90),Z4624,Z7630,(R Z1285 u90 90)⟩,⟨Z2140,Z5508,Z2140,Z2140⟩,⟨(R u127 Z2846 127),Z6599,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z648 79),Z3742,(R Z7267 u82 82),(R u79 Z648 79)⟩,⟨Z1414,(R Z4980 u76 76),Z7730,Z1414⟩,⟨Z2246,Z5846,Z2246,Z2246⟩,⟨(R u63 Z3037 63),Z6929,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z917,(R Z4060 u76 76),(R Z7408 u88 88),Z917⟩,⟨(R Z1552 u90 90),Z5135,(R Z7832 u104 104),(R Z1552 u90 90)⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),Z6163,(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,⟨Z3195,(R (R Z7039 u82 82) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3384,(R Z7138 u104 104),(R u65 Z127 65)⟩,⟨Z1122,Z4326,(R Z7538 u88 88),Z1122⟩,⟨(R u102 Z1969 102),Z5362,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2699 u100 100),Z6414,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u65 Z446 65),Z3618,(R (R Z7214 u82 82) u88 88),(R u65 Z446 65)⟩,⟨(R u26 Z1302 26),Z4699,(R Z7653 u104 104),(R u26 Z1302 26)⟩,⟨Z2156,Z5642,Z2156,Z2156⟩,⟨Z2886,(R Z6650 u104 104),Z2886,Z2886⟩⟩,⟨⟨Z695,Z3800,(R Z7286 u82 82),Z695⟩,⟨Z1471,(R Z5011 u76 76),Z7755,Z1471⟩,⟨Z2313,Z5951,Z2313,Z2313⟩,⟨Z3091,(R Z6954 u88 88),Z3091,Z3091⟩⟩,⟨⟨Z965,(R Z4116 u76 76),Z7434,Z965⟩,⟨Z1630,Z5185,Z1630,Z1630⟩,⟨(R u113 Z2530 113),(R Z6199 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3216,Z7056,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3465,(R Z7157 u104 104),(R u65 Z232 65)⟩,⟨Z1168,Z4444,(R Z7561 u88 88),Z1168⟩,⟨Z2016,Z5401,Z2016,Z2016⟩,⟨Z2753,Z6494,Z2753,Z2753⟩⟩,⟨⟨(R Z507 u76 76),Z3663,(R Z7232 u82 82),(R Z507 u76 76)⟩,⟨Z1364,(R Z4915 u76 76),(R Z7672 u104 104),Z1364⟩,⟨Z2177,Z5729,Z2177,Z2177⟩,⟨(R u113 Z2946 113),Z6691,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z723 u80 80),Z3843,Z7331,(R Z723 u80 80)⟩,⟨Z1503,(R Z5054 u76 76),(R Z7780 u104 104),Z1503⟩,⟨Z2355,Z6079,Z2355,Z2355⟩,⟨Z3113,(R Z6985 u104 104),Z3113,Z3113⟩⟩,⟨⟨(R Z996 u4 4),Z4148,Z7463,(R Z996 u4 4)⟩,⟨Z1712,Z5210,Z1712,Z1712⟩,⟨(R u49 Z2547 49),(R Z6231 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3237 63),(R Z7084 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3247 63),(R Z7089 u88 88),(R u1 Z6 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4170,(R Z7471 u104 104),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1765,Z5220,Z1765,Z1765⟩,⟨(R u113 Z2568 113),Z6255,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z244,Z3493,Z7164,Z244⟩,⟨(R Z1179 u88 88),Z4464,(R Z7566 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2029 u111 111),Z5407,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2774 u38 38),Z6526,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z512,Z3680,(R Z7237 u82 82),Z512⟩,⟨Z1376,(R Z4921 u76 76),Z7679,Z1376⟩,⟨Z2182,Z5735,Z2182,Z2182⟩,⟨(R u113 Z2956 113),Z6703,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z731 15),Z3854,Z7338,(R u15 Z731 15)⟩,⟨Z1508,Z5065,Z7788,Z1508⟩,⟨(R (R Z2372 u38 38) u48 48),Z6091,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨Z3118,Z6992,Z3118,Z3118⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3271 63),Z7109,(R u65 Z28 65)⟩,⟨Z1074,Z4254,(R Z7503 u88 88),Z1074⟩,⟨(R u36 Z1829 36),Z5291,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2632 113),Z6339,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z3539,(R Z7185 u82 82),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1235,Z4524,Z7603,Z1235⟩,⟨Z2122,Z5462,Z2122,Z2122⟩,⟨(R u102 Z2798 102),Z6567,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z590 u4 4),Z3719,(R Z7255 u82 82),(R Z590 u4 4)⟩,⟨Z1402,(R Z4949 u76 76),Z7707,Z1402⟩,⟨Z2223,Z5823,Z2223,Z2223⟩,⟨Z3012,(R (R Z6903 u82 82) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z3879,Z7387,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1534,Z5095,(R Z7819 u104 104),Z1534⟩,⟨(R u112 (R u102 Z2389 102) 112),Z6139,(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u127 Z3164 127),(R Z7019 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3324,Z7125,(R u65 Z66 65)⟩,⟨Z1090,Z4301,(R Z7522 u88 88),Z1090⟩,⟨(R u102 Z1905 102),Z5324,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2680,(R Z6382 u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z3579,(R (R Z7203 u82 82) u88 88),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u26 Z1291 26),Z4648,Z7640,(R u26 Z1291 26)⟩,⟨Z2145,Z5601,Z2145,Z2145⟩,⟨Z2855,Z6615,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z660 79),Z3749,(R (R Z7274 u82 82) u104 104),(R u79 Z660 79)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4989 u76 76),Z7738,(R (R Z1441 u76 76) u90 90)⟩,⟨(R u36 Z2257 36),Z5856,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3056 127),Z6936,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z938,(R Z4076 u76 76),Z7415,Z938⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5145,Z7852,(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2510 49),(R (R Z6178 u82 82) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3200,(R Z7044 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z3436,Z7143,(R u72 (R u68 Z179 68) 72)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4346,(R (R Z7547 u88 88) u104 104),(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5370,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2719 49),Z6439,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z455,Z3635,(R (R Z7220 u82 82) u104 104),Z455⟩,⟨(R u26 Z1307 26),Z4708,Z7658,(R u26 Z1307 26)⟩,⟨Z2166,Z5657,Z2166,Z2166⟩,⟨(R (R Z2909 u88 88) u104 104),Z6667,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z704,Z3816,(R Z7291 u82 82),Z704⟩,⟨Z1482,(R Z5035 u76 76),Z7762,Z1482⟩,⟨Z2327,Z6038,Z2327,Z2327⟩,⟨Z3096,(R Z6964 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z971,Z4125,Z7440,Z971⟩,⟨(R (R Z1656 u80 80) u88 88),Z5195,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2535 113),(R Z6210 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3222,Z7067,Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3252 127),(R Z7093 u88 88),(R u1 Z12 1)⟩,⟨Z1045,Z4184,Z7481,Z1045⟩,⟨Z1791,Z5240,Z1791,Z1791⟩,⟨(R u113 Z2573 113),Z6290,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3500,Z7171,(R (R Z271 u8 8) u38 38)⟩,⟨Z1186,Z4472,Z7575,Z1186⟩,⟨Z2084,Z5415,Z2084,Z2084⟩,⟨(R Z2778 u38 38),Z6538,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z531 15),Z3690,(R (R Z7241 u82 82) u104 104),(R u15 Z531 15)⟩,⟨Z1389,(R Z4930 u76 76),Z7684,Z1389⟩,⟨Z2187,Z5740,Z2187,Z2187⟩,⟨(R u26 Z2972 26),Z6711,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z737 15),Z3861,Z7351,(R u15 Z737 15)⟩,⟨(R u26 Z1512 26),Z5073,Z7796,(R u26 Z1512 26)⟩,⟨(R u112 (R u102 Z2376 102) 112),Z6099,(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3124,Z6999,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 (R u112 Z3293 112) 127),Z7113,(R u65 Z32 65)⟩,⟨Z1078,Z4266,(R Z7507 u88 88),Z1078⟩,⟨(R u36 (R Z1840 u4 4) 36),Z5297,(R u36 (R Z1840 u4 4) 36),(R u36 (R Z1840 u4 4) 36)⟩,⟨(R u113 Z2636 113),(R Z6350 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3546,(R Z7191 u82 82),(R u15 Z314 15)⟩,⟨Z1261,Z4536,(R Z7613 u104 104),Z1261⟩,⟨Z2133,Z5492,Z2133,Z2133⟩,⟨(R u63 Z2814 63),Z6579,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z621 15),Z3726,(R Z7259 u82 82),(R u15 Z621 15)⟩,⟨(R u26 Z1407 26),(R Z4955 u76 76),(R Z7715 u104 104),(R u26 Z1407 26)⟩,⟨(R Z2237 u111 111),Z5831,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3016 u90 90),(R Z6908 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z3883,(R Z7399 u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1542,Z5101,(R Z7825 u104 104),Z1542⟩,⟨Z2393,Z6150,Z2393,Z2393⟩,⟨Z3177,Z7027,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3328,Z7129,(R u1 Z102 1)⟩,⟨Z1094,Z4306,(R Z7528 u88 88),Z1094⟩,⟨(R u102 Z1956 102),Z5345,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2688,(R Z6395 u88 88),Z2688,Z2688⟩⟩,⟨⟨(R u1 Z415 1),Z3594,(R (R Z7207 u82 82) u88 88),(R u1 Z415 1)⟩,⟨(R u26 Z1295 26),Z4668,(R Z7645 u104 104),(R u26 Z1295 26)⟩,⟨Z2149,Z5606,Z2149,Z2149⟩,⟨Z2872,Z6623,Z2872,Z2872⟩⟩,⟨⟨Z686,Z3769,(R Z7278 u82 82),Z686⟩,⟨(R Z1445 u76 76),(R Z4999 u76 76),Z7747,(R Z1445 u76 76)⟩,⟨(R u112 Z2269 112),Z5872,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u127 Z3063 127),Z6941,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z948,(R Z4094 u76 76),Z7423,Z948⟩,⟨Z1606,Z5167,Z1606,Z1606⟩,⟨(R u49 Z2518 49),(R Z6189 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,(R Z7048 u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3452,Z7147,(R u1 Z200 1)⟩,⟨Z1135,Z4362,(R (R Z7551 u88 88) u104 104),Z1135⟩,⟨Z1978,Z5391,Z1978,Z1978⟩,⟨(R u113 Z2733 113),Z6454,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z472,Z3642,(R Z7225 u82 82),Z472⟩,⟨(R u26 Z1314 26),Z4732,Z7664,(R u26 Z1314 26)⟩,⟨Z2170,Z5688,Z2170,Z2170⟩,⟨(R u49 Z2914 49),Z6675,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z715,Z3827,(R Z7309 u88 88),Z715⟩,⟨Z1495,(R Z5040 u76 76),Z7768,Z1495⟩,⟨(R Z2342 u111 111),Z6050,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3105,(R Z6975 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z977,Z4130,Z7445,Z977⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5201,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6218 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3226,Z7072,Z3226,Z3226⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3257 127),Z7097,(R u65 Z20 65)⟩,⟨Z1057,Z4192,(R Z7489 u88 88),Z1057⟩,⟨(R Z1814 u100 100),Z5261,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),Z6302,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3510,(R Z7176 u82 82),(R u72 Z276 72)⟩,⟨Z1193,Z4494,Z7584,Z1193⟩,⟨Z2108,Z5436,Z2108,Z2108⟩,⟨(R u102 Z2787 102),Z6547,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z556 79),Z3699,(R Z7245 u82 82),(R u79 Z556 79)⟩,⟨Z1394,(R Z4937 u76 76),Z7688,Z1394⟩,⟨Z2192,Z5746,Z2192,Z2192⟩,⟨(R u26 Z2984 26),Z6890,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z749 79),Z3866,Z7361,(R u79 Z749 79)⟩,⟨Z1516,Z5081,(R Z7802 u104 104),Z1516⟩,⟨Z2381,Z6110,Z2381,Z2381⟩,⟨(R u63 Z3128 63),Z7007,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3297 127),Z7117,(R u1 Z41 1)⟩,⟨Z1082,Z4282,(R Z7511 u88 88),Z1082⟩,⟨(R Z1892 u38 38),Z5311,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u36 Z2659 36),(R Z6359 u88 88),(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3563,(R (R Z7195 u82 82) u104 104),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1280,Z4548,(R Z7617 u104 104),Z1280⟩,⟨Z2137,Z5502,Z2137,Z2137⟩,⟨(R u127 Z2837 127),Z6594,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z645 79),Z3738,(R Z7263 u82 82),(R u79 Z645 79)⟩,⟨Z1411,(R Z4963 u76 76),Z7723,Z1411⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,⟨(R u63 Z3023 63),(R Z6914 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u26 Z881 26),(R Z4054 u76 76),(R Z7403 u88 88),(R u26 Z881 26)⟩,⟨(R Z1549 u90 90),Z5124,(R Z7829 u104 104),(R Z1549 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6158,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3188,Z7036,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3376,Z7133,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1110,Z4318,(R Z7534 u88 88),Z1110⟩,⟨(R u102 Z1960 102),Z5351,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2696 u100 100),Z6406,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z437 65),Z3615,(R (R Z7211 u82 82) u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1299 26),Z4688,Z7650,(R u26 Z1299 26)⟩,⟨Z2153,Z5636,Z2153,Z2153⟩,⟨Z2881,(R Z6638 u104 104),Z2881,Z2881⟩⟩,⟨⟨Z691,Z3794,(R Z7283 u82 82),Z691⟩,⟨Z1464,(R Z5007 u76 76),(R Z7752 u104 104),Z1464⟩,⟨(R (R Z2292 u76 76) u100 100),Z5931,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3085,(R Z6948 u88 88),Z3085,Z3085⟩⟩,⟨⟨Z952,(R Z4104 u76 76),Z7431,Z952⟩,⟨Z1627,Z5177,Z1627,Z1627⟩,⟨(R u113 Z2527 113),(R Z6195 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3212,(R Z7052 u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3460,(R Z7154 u104 104),(R u65 Z225 65)⟩,⟨Z1154,Z4426,(R Z7557 u88 88),Z1154⟩,⟨Z2001,Z5397,Z2001,Z2001⟩,⟨(R u113 Z2744 113),Z6482,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z492,Z3656,(R Z7229 u82 82),Z492⟩,⟨Z1356,(R Z4909 u76 76),(R Z7669 u104 104),Z1356⟩,⟨Z2174,Z5725,Z2174,Z2174⟩,⟨(R u49 Z2932 49),Z6686,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z719 u80 80),Z3831,(R Z7319 u88 88),(R Z719 u80 80)⟩,⟨Z1500,(R Z5045 u76 76),(R Z7777 u104 104),Z1500⟩,⟨(R Z2347 u111 111),Z6063,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3110,Z6981,Z3110,Z3110⟩⟩,⟨⟨Z985,Z4142,Z7459,Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5206,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6226 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3232 63),Z7081,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3265 63),Z7104,(R u65 Z24 65)⟩,⟨Z1069,Z4234,(R Z7499 u88 88),Z1069⟩,⟨(R u36 Z1821 36),Z5266,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2621 113),Z6314,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3530,(R (R Z7181 u82 82) u104 104),(R u72 Z284 72)⟩,⟨(R Z1203 u8 8),Z4508,Z7592,(R Z1203 u8 8)⟩,⟨Z2113,Z5451,Z2113,Z2113⟩,⟨(R u102 Z2793 102),Z6559,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z586 u4 4),Z3708,(R (R Z7250 u82 82) u104 104),(R Z586 u4 4)⟩,⟨(R u26 Z1398 26),(R Z4944 u76 76),Z7695,(R u26 Z1398 26)⟩,⟨Z2214,Z5818,Z2214,Z2214⟩,⟨Z3002,Z6899,Z3002,Z3002⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z3875,(R Z7378 u104 104),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1520,Z5086,Z7811,Z1520⟩,⟨(R u112 (R u102 Z2385 102) 112),Z6126,(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨(R u127 Z3153 127),Z7015,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3317,(R Z7121 u104 104),(R u1 Z45 1)⟩,⟨Z1086,Z4290,(R Z7518 u88 88),Z1086⟩,⟨Z1897,Z5316,Z1897,Z1897⟩,⟨(R u36 Z2666 36),(R Z6370 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3574,(R Z7199 u82 82),(R u79 Z341 79)⟩,⟨(R Z1286 u90 90),Z4628,Z7631,(R Z1286 u90 90)⟩,⟨Z2141,Z5592,Z2141,Z2141⟩,⟨(R u127 Z2847 127),(R Z6602 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z656 79),Z3743,(R Z7270 u82 82),(R u79 Z656 79)⟩,⟨Z1425,(R Z4983 u76 76),(R Z7734 u104 104),Z1425⟩,⟨(R u36 Z2250 36),Z5850,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3045 127),Z6930,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z922,(R Z4062 u76 76),(R Z7409 u88 88),Z922⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5136,Z7836,(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),Z6166,(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨Z3196,(R Z7040 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3418,Z7139,(R u65 Z128 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4328,(R Z7541 u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u102 Z1970 102),Z5365,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2700,(R Z6422 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z447 65),Z3619,(R Z7215 u82 82),(R u65 Z447 65)⟩,⟨(R u26 Z1303 26),Z4700,Z7654,(R u26 Z1303 26)⟩,⟨Z2159,Z5644,Z2159,Z2159⟩,⟨Z2896,Z6654,Z2896,Z2896⟩⟩,⟨⟨Z696,Z3810,(R Z7287 u82 82),Z696⟩,⟨Z1478,(R Z5029 u76 76),Z7756,Z1478⟩,⟨Z2316,Z6030,Z2316,Z2316⟩,⟨Z3092,(R Z6955 u88 88),Z3092,Z3092⟩⟩,⟨⟨Z966,(R Z4118 u76 76),Z7435,Z966⟩,⟨Z1631,Z5190,Z1631,Z1631⟩,⟨(R u113 Z2531 113),(R Z6202 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3217,Z7057,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3467,Z7158,(R u65 Z233 65)⟩,⟨Z1171,Z4448,(R Z7562 u88 88),Z1171⟩,⟨(R (R Z2024 u104 104) u111 111),Z5402,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2755,Z6495,Z2755,Z2755⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3665,(R Z7233 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨Z1366,(R Z4916 u76 76),Z7673,Z1366⟩,⟨Z2178,Z5730,Z2178,Z2178⟩,⟨(R u113 Z2947 113),Z6694,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z726 15),Z3845,Z7332,(R u15 Z726 15)⟩,⟨Z1504,(R Z5055 u76 76),(R Z7781 u104 104),Z1504⟩,⟨Z2358,Z6082,Z2358,Z2358⟩,⟨Z3114,Z6987,Z3114,Z3114⟩⟩,⟨⟨(R u68 Z1004 68),Z4158,Z7465,(R u68 Z1004 68)⟩,⟨(R Z1737 u38 38),Z5211,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2548 49),Z6234,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3239 63),(R Z7085 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3248 127),(R Z7090 u88 88),(R u1 Z7 1)⟩,⟨Z1023,Z4172,(R Z7472 u104 104),Z1023⟩,⟨(R u36 Z1770 36),Z5221,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2569 113),Z6262,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z247,Z3495,Z7166,Z247⟩,⟨(R Z1180 u88 88),Z4466,Z7567,(R Z1180 u88 88)⟩,⟨(R u36 Z2036 36),Z5409,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2775,Z6530,Z2775,Z2775⟩⟩,⟨⟨(R u15 Z513 15),Z3683,(R Z7238 u82 82),(R u15 Z513 15)⟩,⟨Z1377,(R Z4922 u76 76),Z7680,Z1377⟩,⟨Z2183,Z5736,Z2183,Z2183⟩,⟨(R u113 Z2958 113),Z6706,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z732 15),Z3858,Z7340,(R u15 Z732 15)⟩,⟨Z1509,Z5066,Z7793,Z1509⟩,⟨(R Z2373 u38 38),Z6094,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3119,(R Z6994 u104 104),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3273 63),Z7110,(R u65 Z29 65)⟩,⟨Z1075,Z4256,(R Z7504 u88 88),Z1075⟩,⟨(R u36 Z1830 36),Z5293,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2633 113),Z6342,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3540,(R Z7186 u82 82),(R u102 Z291 102)⟩,⟨(R u26 Z1236 26),Z4528,Z7604,(R u26 Z1236 26)⟩,⟨Z2125,Z5463,Z2125,Z2125⟩,⟨(R u102 Z2799 102),Z6570,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z591 u4 4),Z3721,(R Z7256 u82 82),(R Z591 u4 4)⟩,⟨Z1404,(R Z4950 u76 76),Z7710,Z1404⟩,⟨Z2224,Z5826,Z2224,Z2224⟩,⟨(R Z3013 u90 90),(R Z6905 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z3880,Z7389,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1535,Z5097,(R Z7822 u104 104),Z1535⟩,⟨(R u112 Z2390 112),(R Z6142 u104 104),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3165 127),(R Z7020 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3325,Z7126,(R u65 Z68 65)⟩,⟨Z1091,Z4302,(R (R Z7524 u88 88) u104 104),Z1091⟩,⟨Z1912,Z5325,Z1912,Z1912⟩,⟨Z2682,(R Z6387 u88 88),Z2682,Z2682⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3589,(R (R Z7204 u82 82) u88 88),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u26 Z1292 26),Z4652,Z7641,(R u26 Z1292 26)⟩,⟨Z2146,Z5602,Z2146,Z2146⟩,⟨Z2859,Z6618,Z2859,Z2859⟩⟩,⟨⟨Z669,Z3756,(R (R Z7275 u82 82) u104 104),Z669⟩,⟨(R Z1442 u90 90),(R Z4991 u76 76),Z7740,(R Z1442 u90 90)⟩,⟨Z2258,Z5866,Z2258,Z2258⟩,⟨(R u127 Z3057 127),Z6937,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z939,(R Z4078 u76 76),Z7417,Z939⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5146,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6182 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3201,(R Z7045 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3437,Z7144,(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1129,Z4348,(R (R Z7548 u88 88) u104 104),Z1129⟩,⟨(R u102 Z1975 102),Z5371,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2727 113),Z6442,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z459,Z3637,(R Z7221 u82 82),Z459⟩,⟨(R u26 Z1308 26),Z4724,Z7659,(R u26 Z1308 26)⟩,⟨Z2167,Z5660,Z2167,Z2167⟩,⟨(R (R Z2910 u88 88) u104 104),Z6670,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z705,Z3817,(R Z7292 u82 82),Z705⟩,⟨Z1490,(R Z5036 u76 76),Z7765,Z1490⟩,⟨Z2328,Z6042,Z2328,Z2328⟩,⟨Z3097,Z6970,Z3097,Z3097⟩⟩,⟨⟨Z972,Z4126,Z7441,Z972⟩,⟨(R (R Z1657 u80 80) u88 88),Z5196,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2536 113),(R Z6211 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3223,(R Z7068 u88 88),Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3253 127),(R Z7094 u88 88),(R u1 Z15 1)⟩,⟨Z1046,Z4186,Z7482,Z1046⟩,⟨Z1808,Z5244,Z1808,Z1808⟩,⟨(R u113 Z2575 113),Z6291,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3501,Z7172,(R Z272 u38 38)⟩,⟨Z1187,Z4482,Z7576,Z1187⟩,⟨Z2104,Z5416,Z2104,Z2104⟩,⟨(R Z2779 u38 38),Z6539,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z550 79),Z3692,(R Z7242 u82 82),(R u79 Z550 79)⟩,⟨Z1390,(R Z4934 u76 76),Z7685,Z1390⟩,⟨Z2188,Z5742,Z2188,Z2188⟩,⟨Z2977,(R Z6884 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z741 15),Z3862,Z7352,(R u15 Z741 15)⟩,⟨(R u26 Z1513 26),Z5075,(R Z7798 u104 104),(R u26 Z1513 26)⟩,⟨(R u112 Z2377 112),(R Z6102 u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3125 63),(R Z7002 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3294 127),Z7114,(R u65 Z34 65)⟩,⟨Z1079,Z4268,(R Z7508 u88 88),Z1079⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5304,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨Z2645,(R Z6354 u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u15 Z320 15),Z3547,(R Z7192 u82 82),(R u15 Z320 15)⟩,⟨Z1273,Z4542,(R Z7614 u104 104),Z1273⟩,⟨Z2134,Z5493,Z2134,Z2134⟩,⟨(R u63 Z2815 63),Z6583,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z622 15),Z3733,(R Z7260 u82 82),(R u15 Z622 15)⟩,⟨(R u26 Z1408 26),(R Z4959 u76 76),(R Z7716 u104 104),(R u26 Z1408 26)⟩,⟨(R Z2238 u111 111),Z5835,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3017 u90 90),(R Z6909 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z3885,(R Z7400 u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1546,Z5116,(R Z7826 u104 104),Z1546⟩,⟨(R u102 Z2394 102),Z6151,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3182,Z7029,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,(R Z7130 u104 104),(R u1 Z104 1)⟩,⟨Z1095,Z4308,(R Z7529 u88 88),Z1095⟩,⟨(R u102 Z1957 102),Z5346,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2691,(R Z6398 u88 88),Z2691,Z2691⟩⟩,⟨⟨(R u1 Z424 1),Z3595,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u1 Z424 1)⟩,⟨(R u26 Z1296 26),Z4672,Z7646,(R u26 Z1296 26)⟩,⟨Z2150,Z5607,Z2150,Z2150⟩,⟨Z2875,Z6627,Z2875,Z2875⟩⟩,⟨⟨Z688,Z3771,(R Z7279 u82 82),Z688⟩,⟨(R (R Z1446 u76 76) u90 90),(R Z5004 u76 76),(R Z7748 u104 104),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2271,Z5883,Z2271,Z2271⟩,⟨Z3068,Z6943,Z3068,Z3068⟩⟩,⟨⟨Z949,(R Z4096 u76 76),Z7425,Z949⟩,⟨Z1617,Z5169,Z1617,Z1617⟩,⟨(R u49 Z2524 49),(R Z6190 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,(R Z7049 u82 82),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3454,Z7151,(R u1 Z201 1)⟩,⟨Z1141,Z4364,(R Z7552 u88 88),Z1141⟩,⟨Z1980,Z5394,Z1980,Z1980⟩,⟨(R u113 Z2738 113),Z6458,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3651,(R Z7226 u82 82),(R u26 Z475 26)⟩,⟨Z1341,(R Z4905 u76 76),Z7666,Z1341⟩,⟨Z2171,Z5693,Z2171,Z2171⟩,⟨(R u49 Z2917 49),Z6679,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z716,Z3828,(R (R Z7313 u88 88) u104 104),Z716⟩,⟨Z1496,(R Z5041 u76 76),Z7770,Z1496⟩,⟨(R Z2343 u111 111),Z6054,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3106,Z6977,Z3106,Z3106⟩⟩,⟨⟨Z979,Z4132,(R Z7446 u104 104),Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5202,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,(R Z6219 u82 82),Z2541,Z2541⟩,⟨Z3227,Z7074,Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3259 127),Z7098,(R u65 Z21 65)⟩,⟨Z1058,Z4194,(R Z7490 u88 88),Z1058⟩,⟨(R Z1815 u100 100),Z5262,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),Z6306,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z3517,(R Z7177 u82 82),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1195,Z4496,Z7587,Z1195⟩,⟨Z2109,Z5440,Z2109,Z2109⟩,⟨(R u102 Z2789 102),Z6551,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z557 79),Z3701,(R Z7246 u82 82),(R u79 Z557 79)⟩,⟨(R u26 Z1395 26),(R Z4939 u76 76),(R Z7690 u104 104),(R u26 Z1395 26)⟩,⟨Z2193,Z5750,Z2193,Z2193⟩,⟨Z2986,Z6891,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z751 79),Z3868,Z7367,(R u79 Z751 79)⟩,⟨(R u26 Z1517 26),Z5082,Z7803,(R u26 Z1517 26)⟩,⟨(R u102 Z2382 102),(R Z6114 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3140 63),Z7008,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R u112 Z3298 112) 127),Z7118,(R u1 Z42 1)⟩,⟨Z1083,Z4284,(R Z7512 u88 88),Z1083⟩,⟨(R Z1893 u38 38),Z5312,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2661 36),(R Z6362 u88 88),(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3564,(R Z7196 u82 82),(R u79 (R u72 Z334 72) 79)⟩,⟨(R Z1282 u90 90),Z4550,Z7624,(R Z1282 u90 90)⟩,⟨Z2138,Z5506,Z2138,Z2138⟩,⟨(R u127 Z2840 127),Z6595,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3739,(R Z7264 u82 82),(R u79 Z646 79)⟩,⟨Z1412,(R Z4964 u76 76),Z7726,Z1412⟩,⟨(R u36 Z2244 36),Z5841,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u63 Z3024 63),(R Z6915 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z882 26),(R Z4056 u76 76),(R (R Z7404 u88 88) u104 104),(R u26 Z882 26)⟩,⟨Z1550,Z5126,(R Z7830 u104 104),Z1550⟩,⟨(R u112 Z2492 112),Z6159,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3189,(R Z7037 u82 82),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3378,Z7134,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1111,Z4320,(R Z7536 u88 88),Z1111⟩,⟨(R u102 Z1967 102),Z5352,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2697 u100 100),Z6410,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3616,(R (R Z7212 u82 82) u88 88),(R u65 Z440 65)⟩,⟨(R u26 Z1300 26),Z4692,Z7651,(R u26 Z1300 26)⟩,⟨Z2154,Z5637,Z2154,Z2154⟩,⟨Z2883,(R Z6642 u104 104),Z2883,Z2883⟩⟩,⟨⟨Z692,Z3795,(R Z7284 u82 82),Z692⟩,⟨Z1469,(R Z5009 u76 76),(R Z7753 u104 104),Z1469⟩,⟨Z2295,Z5935,Z2295,Z2295⟩,⟨Z3086,(R Z6949 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z960,(R Z4112 u76 76),Z7432,Z960⟩,⟨Z1628,Z5178,Z1628,Z1628⟩,⟨(R u113 Z2528 113),(R Z6197 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3214,(R Z7054 u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3462,(R Z7155 u104 104),(R u65 Z226 65)⟩,⟨Z1155,Z4428,(R Z7558 u88 88),Z1155⟩,⟨Z2002,Z5398,Z2002,Z2002⟩,⟨(R u113 Z2745 113),Z6490,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z503,Z3660,(R Z7230 u82 82),Z503⟩,⟨Z1362,(R Z4910 u76 76),(R Z7670 u104 104),Z1362⟩,⟨Z2175,Z5726,Z2175,Z2175⟩,⟨(R u113 Z2940 113),Z6687,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z720 u80 80),Z3832,Z7320,(R Z720 u80 80)⟩,⟨(R u26 Z1501 26),(R Z5048 u76 76),(R Z7778 u104 104),(R u26 Z1501 26)⟩,⟨Z2348,Z6067,Z2348,Z2348⟩,⟨Z3111,Z6982,Z3111,Z3111⟩⟩,⟨⟨Z988,Z4144,Z7460,Z988⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5207,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6227 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3233 63),(R Z7082 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3266 63),Z7106,(R u65 Z25 65)⟩,⟨Z1070,Z4242,(R Z7500 u88 88),Z1070⟩,⟨(R u36 Z1823 36),Z5267,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2622 113),Z6330,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z3531,(R Z7182 u82 82),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1205 u8 8),Z4510,Z7596,(R Z1205 u8 8)⟩,⟨Z2115,Z5457,Z2115,Z2115⟩,⟨Z2794,Z6562,Z2794,Z2794⟩⟩,⟨⟨(R Z587 u4 4),Z3710,(R Z7251 u82 82),(R Z587 u4 4)⟩,⟨Z1399,(R Z4945 u76 76),(R Z7698 u104 104),Z1399⟩,⟨Z2217,Z5820,Z2217,Z2217⟩,⟨Z3003,Z6900,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z759 15),Z3876,(R Z7380 u104 104),(R u15 Z759 15)⟩,⟨Z1528,Z5087,Z7814,Z1528⟩,⟨(R u112 Z2386 112),Z6130,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3154 127),(R Z7016 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3318,Z7122,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1087,Z4292,(R Z7519 u88 88),Z1087⟩,⟨(R u102 Z1899 102),Z5319,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u36 Z2667 36),(R Z6371 u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u79 Z343 79),Z3575,(R Z7200 u82 82),(R u79 Z343 79)⟩,⟨Z1287,Z4632,Z7632,Z1287⟩,⟨Z2142,Z5593,Z2142,Z2142⟩,⟨(R u127 Z2849 127),Z6607,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z657 79),Z3745,(R Z7271 u82 82),(R u79 Z657 79)⟩,⟨Z1427,(R Z4984 u76 76),Z7735,Z1427⟩,⟨(R u36 Z2251 36),Z5851,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3049 127),(R Z6932 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z925,(R Z4064 u76 76),(R Z7410 u88 88),Z925⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5137,Z7845,(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),Z6167,(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨Z3197,(R Z7041 u82 82),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3432,Z7140,(R u65 Z129 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4340,(R Z7543 u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5366,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2706 49),Z6430,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3620,(R Z7216 u82 82),(R u65 Z449 65)⟩,⟨(R u26 Z1304 26),Z4702,Z7655,(R u26 Z1304 26)⟩,⟨Z2162,Z5650,Z2162,Z2162⟩,⟨(R Z2906 u104 104),Z6655,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z697,Z3811,(R Z7288 u82 82),Z697⟩,⟨Z1479,(R Z5030 u76 76),Z7758,Z1479⟩,⟨Z2318,Z6031,Z2318,Z2318⟩,⟨Z3093,(R Z6956 u88 88),Z3093,Z3093⟩⟩,⟨⟨Z967,(R Z4120 u76 76),Z7436,Z967⟩,⟨Z1645,Z5191,Z1645,Z1645⟩,⟨(R u113 Z2532 113),(R Z6203 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3218,Z7058,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3488,Z7159,(R u65 Z237 65)⟩,⟨Z1174,Z4450,(R Z7563 u88 88),Z1174⟩,⟨(R (R Z2025 u104 104) u111 111),Z5403,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2762,Z6514,Z2762,Z2762⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3666,(R Z7234 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨Z1369,(R Z4918 u76 76),Z7676,Z1369⟩,⟨Z2179,Z5731,Z2179,Z2179⟩,⟨(R u113 Z2952 113),Z6695,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z727 15),Z3847,Z7333,(R u15 Z727 15)⟩,⟨(R u26 Z1505 26),Z5057,Z7782,(R u26 Z1505 26)⟩,⟨Z2367,Z6083,Z2367,Z2367⟩,⟨Z3115,Z6989,Z3115,Z3115⟩⟩,⟨⟨Z1005,Z4160,Z7467,Z1005⟩,⟨(R u102 Z1755 102),Z5214,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2549 49),Z6242,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3241 63),(R Z7086 u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38741 ok38741)
