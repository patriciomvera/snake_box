import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s35973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 9002983986652628320312) (lf 57349)) (node (lf 303139) (lf 119859854442586) (lf 303139) (lf 303139)) (node (lf 1613961) (lf 138550948364346) (lf 1613961) (lf 1613961)) (node (lf 1990771) (lf 8707493781512778776584) (lf 1990771) (lf 1990771))) (node (node (lf 11342520453) (lf 3539315) (lf 11342520453) (lf 11342520453)) (node (lf 90068884532267570048622626) (lf 14630469648) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 48934106488855) (lf 134155384815679) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554777) (lf 108861583835156) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (node (lf 7852204053) (lf 8043555127638289121320) (lf 7852204053) (lf 7852204053)) (node (lf 876645) (lf 105015306240036) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 990910671452045348) (lf 1007735) (lf 1007735))) (node (node (lf 14698111123) (lf 963870386754863158) (lf 14698111123) (lf 14698111123)) (node (lf 12550774941) (lf 9297996777246626889772) (lf 12550774941) (lf 12550774941)) (node (lf 13282196226605860028456) (lf 15839256684) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3293461) (lf 118759604551736) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3162451) (lf 9003056064037875679324) (lf 1597579)) (node (lf 30239321546759) (lf 837755296490422288) (lf 30239321546759) (lf 30239321546759)) (node (lf 1053962173196812426) (lf 12885819456) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 118756383326216) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624500363) (lf 3441021) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 6862945485923151052828) (lf 1417261) (lf 1417261)) (node (lf 189124053827673) (lf 1004413776705437704) (lf 189124053827673) (lf 189124053827673)) (node (lf 9187586568371679461560) (lf 8560262109091584475156) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85771907383428) (lf 92369916117032) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 9297978760649094119464) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925315) (lf 134153237332004) (lf 1925315) (lf 1925315)) (node (lf 1958111) (lf 127554489745446) (lf 1958111) (lf 1958111))) (node (node (lf 10478164982626875768844) (lf 1116999922454822970) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1581247) (lf 138550008840236) (lf 1581247) (lf 1581247)) (node (lf 7181262891) (lf 1099000916571226162) (lf 7181262891) (lf 7181262891)) (node (lf 3309861) (lf 120959567364166) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 1116985074618007568) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14832672909) (lf 119861129461846) (lf 14832672909) (lf 14832672909)) (node (lf 138554908754148) (lf 1044912086343516172) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11610988677) (lf 107213658325008) (lf 11610988677) (lf 11610988677)) (node (lf 96218744414351) (lf 102265050841116) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410684874907) (lf 1004403881369075724) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 12348489764) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416376981) (lf 819749701120606252) (lf 12416376981) (lf 12416376981)) (node (lf 8120705081) (lf 92365419823144) (lf 8120705081) (lf 8120705081)) (node (lf 15906709733) (lf 1004400584847409194) (lf 15906709733) (lf 15906709733)) (node (lf 17249050817) (lf 101166478721066) (lf 17249050817) (lf 17249050817))) (node (node (lf 270351) (lf 1597518) (lf 270351) (lf 270351)) (node (lf 680003) (lf 95663954706478) (lf 680003) (lf 680003)) (node (lf 62129722662957) (lf 1004418178778546244) (lf 62129722662957) (lf 62129722662957)) (node (lf 3522863) (lf 134154915053656) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3506539) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 100062001020944) (lf 101716168335497) (lf 101716168335497)) (node (lf 12470512451469747699730) (lf 1135024762163822678) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781943) (lf 8117396131735627300876) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143082815497) (lf 136352529055760) (lf 18143082815497) (lf 18143082815497)) (node (lf 133603213631667) (lf 138548935098396) (lf 133603213631667) (lf 133603213631667)) (node (lf 16980353181) (lf 860288693830090772) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025498824900700) (lf 972878680487821348) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 972865490509791368) (lf 107213927350316) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11584834533905444192282) (lf 1116985074618597416) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15638257863) (lf 13289119814) (lf 15638257863) (lf 15638257863)) (node (lf 3227913) (lf 9002983978956046925866) (lf 3227913) (lf 3227913))) (node (node (lf 1564823) (lf 1335392) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 136351656640566) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211051) (lf 1062972121162809418) (lf 7584211051) (lf 7584211051)) (node (lf 3506491) (lf 8707836078174203740210) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 8707908139066776682552) (lf 155659)) (node (lf 1368227) (lf 1135026965952036954) (lf 1368227) (lf 1368227)) (node (lf 1908953) (lf 1116994970223116346) (lf 1908953) (lf 1908953)) (node (lf 7852679219) (lf 747672307484622856) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885787659) (lf 3375481) (lf 2885787659) (lf 2885787659)) (node (lf 96218878664843) (lf 16912449552) (lf 96218878664843) (lf 96218878664843)) (node (lf 103367511432038939215052822) (lf 122604673597448) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283625) (lf 127553281785876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013723795) (lf 89620667432988) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460663029780) (lf 9297933724652820332584) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 876579) (lf 107764957872164) (lf 876579) (lf 876579)) (node (lf 2105595) (lf 1062970465587003428) (lf 2105595) (lf 2105595))) (node (node (lf 8043618171440365453450) (lf 107214598438966) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123821) (lf 8043645201829859950636) (lf 16980123821) (lf 16980123821)) (node (lf 16712016101) (lf 860288695843356722) (lf 16712016101) (lf 16712016101)) (node (lf 3473693) (lf 134152767569976) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3342675) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 981870486713761808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663117) (lf 981890279399964736) (lf 1663117) (lf 1663117)) (node (lf 9224480056519836713138) (lf 134149546344456) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559941) (lf 3383707) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 7895963154052764991516) (lf 59926403915789) (lf 59926403915789)) (node (lf 2040025) (lf 1062954524547579912) (lf 2040025) (lf 2040025)) (node (lf 8389615731) (lf 801731996492808228) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838659591) (lf 11274838056) (lf 5838659591) (lf 5838659591)) (node (lf 7010591510958326464662) (lf 8043618178033072422952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929278100447367282850) (lf 1004400584578973734) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105473) (lf 9002812839971183280166) (lf 2105473) (lf 2105473))) (node (node (lf 14832345243) (lf 105564055650368) (lf 14832345243) (lf 14832345243)) (node (lf 1581121) (lf 9150566939844758159404) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 1004413779926663224) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 118760812511306) (lf 3309863) (lf 3309863)))) (node (node (node (lf 882786900221427845) (lf 3490145) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 22542605918217) (lf 864785690750451728) (lf 22542605918217) (lf 22542605918217)) (node (lf 43435743043599) (lf 138552827412566) (lf 43435743043599) (lf 43435743043599)) (node (lf 8121147479) (lf 93467883945996) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 105564055535632) (lf 1140973579) (lf 1140973579)) (node (lf 855780147877691534) (lf 8043645193033766928412) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029609626) (lf 1004418175020449804) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 14093533220) (lf 16846250171) (lf 16846250171))) (node (node (lf 14564139159) (lf 878304193461829676) (lf 14564139159) (lf 14564139159)) (node (lf 12953526455) (lf 11275075624) (lf 12953526455) (lf 12953526455)) (node (lf 15906676933) (lf 1004413778987139114) (lf 15906676933) (lf 15906676933)) (node (lf 3187075) (lf 115460130095146) (lf 3187075) (lf 3187075))) (node (node (lf 778263) (lf 10939662414) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 11677859886) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314407980) (lf 1098986074036666436) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3391797) (lf 129757942218856) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3260781) (lf 13355901063) (lf 13355901063)) (node (lf 101166412513416) (lf 102261024309264) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605092909203) (lf 1117012562409160794) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440393817) (lf 9003001976861882023948) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1224996691971784716) (lf 756690503801831452) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1089973376620322978) (lf 1116978477548699676) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778331) (lf 1004418175557320724) (lf 778331) (lf 778331)) (node (lf 16980599021) (lf 1098979471933243428) (lf 16980599021) (lf 16980599021))) (node (node (lf 972878685320413320) (lf 1135001672419401772) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12550824107) (lf 7084333445201925619756) (lf 12550824107) (lf 12550824107)) (node (lf 16577781959) (lf 14094426194) (lf 16577781959) (lf 16577781959)) (node (lf 3195149) (lf 108863597101106) (lf 3195149) (lf 3195149))) (node (node (lf 8191210140627507527822) (lf 1597552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1035945575395639430) (lf 1116992771199860790) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449960527) (lf 1062972121699680338) (lf 7449960527) (lf 7449960527)) (node (lf 3408193) (lf 8117450199120411656248) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 7969903274725300846660) (lf 1204357)) (node (lf 2751766533) (lf 138549404860512) (lf 2751766533) (lf 2751766533)) (node (lf 1044953874094915720) (lf 9298276008120105762874) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8255332403) (lf 1044909887320260616) (lf 8255332403) (lf 8255332403))) (node (node (lf 9597722763) (lf 3473785) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 7516979216) (lf 102816082649227) (lf 102816082649227)) (node (lf 8191327264458147414166) (lf 14966390792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641238713) (lf 7969822183543728963604) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161436819) (lf 1116999920441557020) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 783718700582027304) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 122609103093796) (lf 1990885) (lf 1990885)) (node (lf 2105535) (lf 1099008059235991588) (lf 2105535) (lf 2105535))) (node (node (lf 18143888187405) (lf 107214866595898) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551351525548) (lf 9298023798844391161900) (lf 138551351525548) (lf 138551351525548)) (node (lf 1117020816129425576) (lf 1004411580500721714) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440927) (lf 118760409858116) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3277145) (lf 4630585349) (lf 4630585349)) (node (lf 96218610196615) (lf 1134992876326060048) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832722061) (lf 1135012667536048192) (lf 14832722061) (lf 14832722061)) (node (lf 8389599349) (lf 9002893888271801679880) (lf 8389599349) (lf 8389599349))) (node (node (lf 9887652997286160605194) (lf 3539327) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130303739125901) (lf 94568469331996) (lf 130303739125901) (lf 130303739125901)) (node (lf 51133398278171) (lf 105012755988492) (lf 51133398278171) (lf 51133398278171)) (node (lf 8255332411) (lf 1044926379994693668) (lf 8255332411) (lf 8255332411))) (node (node (lf 1499287) (lf 107213658783784) (lf 1499287) (lf 1499287)) (node (lf 9076653868811560468630) (lf 864783492666884136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7047258181) (lf 1004413778718703654) (lf 7047258181) (lf 7047258181)) (node (lf 8658067521) (lf 8560118003799113007142) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832378013) (lf 13087801408) (lf 14832378013) (lf 14832378013)) (node (lf 1441222253865320480) (lf 9298276000423524368428) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16846250187) (lf 990893079265796152) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 134153975529546) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3228003) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 94564442800144) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644899552838074382) (lf 138553095848026) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986667575) (lf 108861046964236) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154239499) (lf 1597456) (lf 3154239499) (lf 3154239499)) (node (lf 1466419) (lf 10469621788) (lf 1466419) (lf 1466419)) (node (lf 53332555816989) (lf 1099000914021089292) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727732084845) (lf 15838576676) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416360585) (lf 13087637548) (lf 12416360585) (lf 12416360585)) (node (lf 16711622839) (lf 963862685677174824) (lf 16711622839) (lf 16711622839)) (node (lf 7986815079) (lf 1099000916034355242) (lf 7986815079) (lf 7986815079)) (node (lf 3252619) (lf 129753781469226) (lf 3252619) (lf 3252619))) (node (node (lf 1319055) (lf 138551552344142) (lf 1319055) (lf 1319055)) (node (lf 1459221259480481796) (lf 837769593765707830) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 139104127639725) (lf 1004421477447696454) (lf 139104127639725) (lf 139104127639725)) (node (lf 3408183) (lf 7748461271151486107698) (lf 3408183) (lf 3408183)))) (node (node (node (lf 22541129293831) (lf 3375473) (lf 22541129293831) (lf 22541129293831)) (node (lf 1044936279962468488) (lf 105558351282192) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1089988771729391762) (lf 138546787516512) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 882786895388770324) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1543675923) (lf 819744752848519196) (lf 1543675923) (lf 1543675923)) (node (lf 3825623077) (lf 9298275991627431346204) (lf 3825623077) (lf 3825623077)) (node (lf 1827031) (lf 1098983322371915796) (lf 1827031) (lf 1827031)) (node (lf 17249050861) (lf 1098986069003108388) (lf 17249050861) (lf 17249050861))) (node (node (lf 6107144219) (lf 11678277678) (lf 6107144219) (lf 6107144219)) (node (lf 16845856939) (lf 819749695416352812) (lf 16845856939) (lf 16845856939)) (node (lf 66528037642343) (lf 14496292952) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 120958225186866) (lf 3375377) (lf 3375377))) (node (node (lf 6509830173) (lf 16913031292) (lf 6509830173) (lf 6509830173)) (node (lf 13356277897) (lf 105565599039546) (lf 13356277897) (lf 13356277897)) (node (lf 131407344877742) (lf 1099000919121363032) (lf 131407344877742) (lf 131407344877742)) (node (lf 3522881) (lf 7969903268128231079992) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3408207) (lf 9002983996548232970314) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 138551552344176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328513094792527882) (lf 1135012667535769664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 93467615510536) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 3309947) (lf 11476787339) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 138546787516432) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1777753) (lf 1004403881100640264) (lf 1777753) (lf 1777753)) (node (lf 136904835801273) (lf 7969903248337021779988) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1946329093) (lf 878296496611885096) (lf 1946329093) (lf 1946329093)) (node (lf 101717107957927) (lf 100066832859176) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990887) (lf 120959097602084) (lf 1990887) (lf 1990887)) (node (lf 2056383) (lf 107763280150566) (lf 2056383) (lf 2056383))) (node (node (lf 85837127537679366701088780) (lf 102265520914490) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 532543) (lf 119858310889516) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 1004423675128807474) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 134153572876356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3178845) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 837761893560287248) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613965) (lf 917582) (lf 1613965) (lf 1613965)) (node (lf 139104933028069) (lf 801717702841630732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537246859) (lf 10939531331) (lf 10537246859) (lf 10537246859)) (node (lf 11142112669538808283150) (lf 783712102304301084) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033349713947) (lf 12818939916) (lf 50033349713947) (lf 50033349713947)) (node (lf 114248065300118170422165562) (lf 945849385739436068) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 12282159239) (lf 1134999473395925027) (lf 12282159239) (lf 12282159239)) (node (lf 8120639543) (lf 864783494948585512) (lf 8120639543) (lf 8120639543)) (node (lf 7315693605) (lf 1062972118746890278) (lf 7315693605) (lf 7315693605)) (node (lf 8657969249) (lf 9003001991155533185062) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832345229) (lf 105564055928896) (lf 14832345229) (lf 14832345229)) (node (lf 1597507) (lf 105564793733166) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 1099000916973879352) (lf 1941613) (lf 1941613)) (node (lf 3408175) (lf 134154512400466) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 11677319184) (lf 57728185999369) (lf 57728185999369)) (node (lf 63227757748243) (lf 16643981424) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130743) (lf 129751768203276) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 10939531280) (lf 11745222795) (lf 11745222795)) (node (lf 3959840787) (lf 119857237147676) (lf 3959840787) (lf 3959840787)) (node (lf 1567320846489067548) (lf 12819005460) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 14020102025499227619436) (lf 945853783786012708) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14563942537) (lf 981891932693938220) (lf 14563942537) (lf 14563942537)) (node (lf 16711622825) (lf 9298140890235679752232) (lf 16711622825) (lf 16711622825)) (node (lf 7986798631) (lf 12819300408) (lf 7986798631) (lf 7986798631)) (node (lf 3326211) (lf 7969822195638356869162) (lf 3326211) (lf 3326211))) (node (node (lf 1269903) (lf 14630469667) (lf 1269903) (lf 1269903)) (node (lf 1613957) (lf 12214452278) (lf 1613957) (lf 1613957)) (node (lf 15906676909) (lf 1099000917913403462) (lf 15906676909) (lf 15906676909)) (node (lf 3359035) (lf 8707691962986127622194) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972292462395396) (lf 3482023) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 25841543503883) (lf 1135012667535654928) (lf 25841543503883) (lf 25841543503883)) (node (lf 48934106587207) (lf 122607492390962) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 93468420816916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3422740499) (lf 864780749122306076) (lf 3422740499) (lf 3422740499)) (node (lf 7852154917) (lf 7084324435803647606824) (lf 7852154917) (lf 7852154917)) (node (lf 106390194929471084095537184) (lf 122606955348004) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980484317) (lf 972888576092618788) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537361547) (lf 107214061568046) (lf 10537361547) (lf 10537361547)) (node (lf 9224227823600260169882) (lf 7084387488397454164012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 66528037642281) (lf 15570108479) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522833) (lf 107764488110136) (lf 3522833) (lf 3522833))) (node (node (lf 1319069) (lf 117660831318102) (lf 1319069) (lf 1319069)) (node (lf 15638143175) (lf 119859250413626) (lf 15638143175) (lf 15638143175)) (node (lf 1657386792662171752) (lf 630578717038575624) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227973) (lf 9002956965054864048184) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 8560280143281303289912) (lf 90117)) (node (lf 319523) (lf 119857707090010) (lf 319523) (lf 319523)) (node (lf 15638143173) (lf 963872582355566650) (lf 15638143173) (lf 15638143173)) (node (lf 7986913395) (lf 666607514057605128) (lf 7986913395) (lf 7986913395))) (node (node (lf 1122437) (lf 3277173) (lf 1122437) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 786448) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 65426781003847) (lf 860264503768612872) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554745) (lf 115458653700116) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 10403094675) (lf 10403094675)) (node (lf 7852040213) (lf 774711501327269928) (lf 7852040213) (lf 7852040213)) (node (lf 876647) (lf 122607492284452) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 1044953867785797668) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 100066497658934) (lf 12550627467) (lf 12550627467)) (node (lf 16980074669) (lf 864785691690139692) (lf 16980074669) (lf 16980074669)) (node (lf 16712016103) (lf 15839518828) (lf 16712016103) (lf 16712016103)) (node (lf 3326229) (lf 120958627840056) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3227987) (lf 9003074085033454960744) (lf 1335443)) (node (lf 56628540153895) (lf 864776894657298448) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663173) (lf 136352327729216) (lf 1663173) (lf 1663173)) (node (lf 16846315731) (lf 120955406614536) (lf 16846315731) (lf 16846315731))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 7084306414808068325404) (lf 24741897609229) (lf 24741897609229)) (node (lf 16711885015) (lf 1004418174752014344) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302006923448) (lf 9002983966861419020308) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1237015) (lf 107213658636328) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 7084387486198430908456) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925283) (lf 134155384815652) (lf 1925283) (lf 1925283)) (node (lf 1958079) (lf 129753513033766) (lf 1958079) (lf 1958079))) (node (node (lf 86322065875085) (lf 1135009371618508858) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 963864885774172204) (lf 1564859) (lf 1564859)) (node (lf 109412288176133265261412394) (lf 882810542673657912) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3326245) (lf 127556637229126) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1134999473395925008) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906414733) (lf 14362083414) (lf 15906414733) (lf 15906414733)) (node (lf 138555110105316) (lf 1062926485121433612) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11611119757) (lf 94568939094032) (lf 11611119757) (lf 11611119757)) (node (lf 131403384971431) (lf 837755300114546716) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029675210) (lf 1004410478438940684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 13153894436) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563860629) (lf 878301994438541356) (lf 14563860629) (lf 14563860629)) (node (lf 8120639529) (lf 1134999473396236328) (lf 8120639529) (lf 8120639529)) (node (lf 16443580645) (lf 860288695306485802) (lf 16443580645) (lf 16443580645)) (node (lf 17249018049) (lf 107763548586026) (lf 17249018049) (lf 17249018049))) (node (node (lf 221207) (lf 119859854393422) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 117659421818926) (lf 1614019) (lf 1614019)) (node (lf 68727060930605) (lf 1004421477313478724) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162419) (lf 127558113624156) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 100063074762768) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668770955282) (lf 1117010363386036310) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577650871) (lf 9002839847275296391180) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035172900632860393480) (lf 138549404860432) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133602945163411) (lf 981870488190664732) (lf 133602945163411) (lf 133602945163411)) (node (lf 138553297944732) (lf 1004403881905946644) (lf 138553297944732) (lf 138553297944732)) (node (lf 139105067245805) (lf 990893079265738788) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 972878685320429716) (lf 1116987276527599660) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11585104751532957909034) (lf 9298275998224501112872) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15638257831) (lf 14966898758) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 9003001993354556440618) (lf 3293449) (lf 3293449))) (node (node (lf 1826967) (lf 786499) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 138550679928886) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211047) (lf 1099000918181838922) (lf 7584211047) (lf 7584211047)) (node (lf 3522875) (lf 9002983983354093436978) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 9003056044246666379320) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 10939662432) (lf 1400995) (lf 1400995)) (node (lf 1777801) (lf 1135009369001033786) (lf 1777801) (lf 1777801)) (node (lf 7986896979) (lf 9127100424) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033271307) (lf 3408249) (lf 5033271307) (lf 5033271307)) (node (lf 129204361732267) (lf 119853210615824) (lf 129204361732267) (lf 129204361732267)) (node (lf 135804250415315) (lf 1004393985495842824) (lf 135804250415315) (lf 135804250415315)) (node (lf 141303956283609) (lf 129752305074196) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161207443) (lf 107212853477404) (lf 14161207443) (lf 14161207443)) (node (lf 1387172460662915092) (lf 7084333443002902364200) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 106994141370981130044981282) (lf 122608700391460) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105591) (lf 1098999263142838308) (lf 2105591) (lf 2105591))) (node (node (lf 1286173) (lf 1135007172595253302) (lf 1286173) (lf 1286173)) (node (lf 16980123805) (lf 864785692898099244) (lf 16980123805) (lf 16980123805)) (node (lf 136904835899561) (lf 1004403883919212594) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490077) (lf 108864805060676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 85768349646864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906463941) (lf 9298140903429819285568) (lf 15906463941) (lf 15906463941)) (node (lf 2007157) (lf 7231925392399170682888) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 1351139264859291660) (lf 756690505747988508) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1794139) (lf 1062972116733624328) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 828753594659684388) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 13087604776) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 837761896110571560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 1004403883113906214) (lf 1876069) (lf 1876069)) (node (lf 8658067577) (lf 7305739406784581795878) (lf 8658067577) (lf 8658067577))) (node (node (lf 88521223348365) (lf 105558351306816) (lf 88521223348365) (lf 88521223348365)) (node (lf 1441187619047669792) (lf 9298140892434703007788) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15906726059) (lf 1004418177973239864) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 120959835799626) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 94563234840592) (lf 57727112241189) (lf 57727112241189)) (node (lf 12322848423038629232654) (lf 14630518874) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 8121147447) (lf 97865930522636) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973575) (lf 10939383824) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664260774) (lf 864776896805077020) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956382669815962) (lf 1004421473555382284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 14496235556) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805747849) (lf 94568939372588) (lf 10805747849) (lf 10805747849)) (node (lf 136902151184567) (lf 11275206696) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443547845) (lf 1004421475568648234) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 118758665027626) (lf 3195139) (lf 3195139))) (node (node (lf 86441664369572614215221262) (lf 13087146062) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 136351119769646) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590572) (lf 1099000917779185732) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3424565) (lf 134155988795496) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 127555698237606) (lf 102262098051088) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361344659) (lf 1135026961187209306) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528440295513) (lf 8707908114877520871436) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1224996691971784712) (lf 878294296783290396) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1089971177395601554) (lf 1134992876326617116) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778327) (lf 1004421474092253204) (lf 778327) (lf 778327)) (node (lf 16980599005) (lf 972885277557686308) (lf 16980599005) (lf 16980599005))) (node (node (lf 1269787) (lf 1135014320024813612) (lf 1269787) (lf 1269787)) (node (lf 12550824091) (lf 95669054717996) (lf 12550824091) (lf 12550824091)) (node (lf 16577781927) (lf 14966997074) (lf 16577781927) (lf 16577781927)) (node (lf 3244301) (lf 111062620389426) (lf 3244301) (lf 3244301))) (node (node (lf 1318945) (lf 16644595832) (lf 1318945) (lf 1318945)) (node (lf 1630405) (lf 1135007169977778230) (lf 1630405) (lf 1630405)) (node (lf 7449731119) (lf 1099000918718709842) (lf 7449731119) (lf 7449731119)) (node (lf 3440961) (lf 8117459206319666413624) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 9002983993249698086980) (lf 1335429)) (node (lf 6778331173) (lf 138551552344160) (lf 6778331173) (lf 6778331173)) (node (lf 1663051) (lf 12885540928) (lf 1663051) (lf 1663051)) (node (lf 7718199347) (lf 91268592222216) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 129205167055019) (lf 136347495694352) (lf 129205167055019) (lf 129205167055019)) (node (lf 9076798002144061571222) (lf 860285394489851912) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 7969876226739257507860) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7748434236364146507923) (lf 1134996726765027356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 783718701655769128) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876163) (lf 115461539381284) (lf 1876163) (lf 1876163)) (node (lf 2056439) (lf 93469628776486) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521677) (lf 13087752250) (lf 51129505521677) (lf 51129505521677)) (node (lf 138551351525532) (lf 11543363628) (lf 138551351525532) (lf 138551351525532)) (node (lf 1925227) (lf 1004413779524010034) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 120959433146436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 127005338443943) (lf 774711497837576208) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906463885) (lf 14362001486) (lf 15906463885) (lf 15906463885)) (node (lf 8121131109) (lf 666609713080860684) (lf 8121131109) (lf 8121131109))) (node (node (lf 9887652997285959254020) (lf 92369916026920) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15906218125) (lf 8043555121041219354652) (lf 15906218125) (lf 15906218125)) (node (lf 67626206978123) (lf 122604942032908) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255266907) (lf 1062940778772611108) (lf 8255266907) (lf 8255266907))) (node (node (lf 1761431) (lf 92369916395560) (lf 1761431) (lf 1761431)) (node (lf 1515577) (lf 105564391079976) (lf 1515577) (lf 1515577)) (node (lf 7047258149) (lf 1004418176765280294) (lf 7047258149) (lf 7047258149)) (node (lf 8658034801) (lf 8707691956389057855526) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312397) (lf 963875884313002048) (lf 10537312397) (lf 10537312397)) (node (lf 12953526433) (lf 100067235512366) (lf 12953526433) (lf 12953526433)) (node (lf 16846250155) (lf 1004423675531460664) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 118761349382226) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3260771) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 1116987273641295888) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 917600) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 118756651761676) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301723147) (lf 117660831105040) (lf 5301723147) (lf 5301723147)) (node (lf 3959873587) (lf 85768350056476) (lf 3959873587) (lf 3959873587)) (node (lf 68725718605853) (lf 105013292859412) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732019293) (lf 16375513124) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14563844233) (lf 963864889196724268) (lf 14563844233) (lf 14563844233)) (node (lf 12953526441) (lf 9150548923247225389096) (lf 12953526441) (lf 12953526441)) (node (lf 7047274567) (lf 11945893938) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 134151828045866) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 14362001443) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 105565330604086) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726061) (lf 1004423676470984774) (lf 15906726061) (lf 15906726061)) (node (lf 3424567) (lf 7969822200036403380274) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541129293829) (lf 3408241) (lf 22541129293829) (lf 22541129293829)) (node (lf 127555698237576) (lf 12885426192) (lf 127555698237576) (lf 127555698237576)) (node (lf 1089990970752647314) (lf 1135043453861691488) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621024345) (lf 972858889278357524) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1812111379) (lf 878301993364799516) (lf 1812111379) (lf 1812111379)) (node (lf 3825623061) (lf 6420241649148895789096) (lf 3825623061) (lf 3825623061)) (node (lf 53332555800609) (lf 1099000914557960212) (lf 53332555800609) (lf 53332555800609)) (node (lf 17249050845) (lf 972886377069330468) (lf 17249050845) (lf 17249050845))) (node (node (lf 3959644179) (lf 11677491246) (lf 3959644179) (lf 3959644179)) (node (lf 16845856923) (lf 100067101294636) (lf 16845856923) (lf 16845856923)) (node (lf 62129454243881) (lf 14967046232) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408145) (lf 127555295051826) (lf 3408145) (lf 3408145))) (node (node (lf 4362346513) (lf 981902379597906006) (lf 4362346513) (lf 4362346513)) (node (lf 1777863) (lf 8043645209526441345082) (lf 1777863) (lf 1777863)) (node (lf 62129856946281) (lf 1099005865245966440) (lf 62129856946281) (lf 62129856946281)) (node (lf 3547567) (lf 7969939296925250109496) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 9003002018643323879512) (lf 1597575)) (node (lf 1368103) (lf 1135043458626453624) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 117660629778496) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 97865662087176) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 1135043453861691408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526963769431) (lf 882810539452432392) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360920) (lf 7969939277134040809492) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1243008891726479364) (lf 819747502097350696) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 101717107957911) (lf 7896026211044618059816) (lf 101717107957911) (lf 101717107957911)) (node (lf 1892547) (lf 122610311200804) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 108862791794726) (lf 2023663) (lf 2023663))) (node (node (lf 10478164982626875818004) (lf 107214866743354) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 516155) (lf 11543511084) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 1044940128856637490) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 111063962566726) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3244381) (lf 4630683653) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 864783491727163408) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1941725) (lf 16643981390) (lf 1941725) (lf 1941725)) (node (lf 1135043461982863588) (lf 828739301008506892) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11610988683) (lf 89620666875920) (lf 11610988683) (lf 11610988683)) (node (lf 11142328850567594852390) (lf 95667980976156) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 104576584825608357357961242) (lf 14966423564) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 972870983906312228) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 1134999476013858856) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558569) (lf 9150449844055423057960) (lf 35737953558569) (lf 35737953558569)) (node (lf 7852564549) (lf 1099000915765919782) (lf 7852564549) (lf 7852564549)) (node (lf 8657969217) (lf 8707908129171172032550) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 105560633008192) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 565315) (lf 864786793483468846) (lf 565315) (lf 565315)) (node (lf 68727060930667) (lf 891820491177246788) (lf 68727060930667) (lf 68727060930667)) (node (lf 3440943) (lf 120960775323736) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 9597689991) (lf 9597689991)) (node (lf 10920724715757726105608) (lf 837769590141796368) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 63228026183699) (lf 16912449648) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880279) (lf 134149814779916) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 13087014928) (lf 11745222791) (lf 11745222791)) (node (lf 63225878437907) (lf 10469769244) (lf 63225878437907) (lf 63225878437907)) (node (lf 16980353243) (lf 14966489108) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025499227619420) (lf 990889780730806308) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14564139169) (lf 94568939520044) (lf 14564139169) (lf 14564139169)) (node (lf 1116998273120780456) (lf 92366493712424) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6912794663) (lf 14966784056) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 7969876238833885413418) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 14631067738) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 119858981978166) (lf 1630279) (lf 1630279)) (node (lf 16980484269) (lf 1004418179181199434) (lf 16980484269) (lf 16980484269)) (node (lf 3391803) (lf 7305793456577180106802) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1188972292932182020) (lf 3506545) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 32438747488267) (lf 638992) (lf 32438747488267) (lf 32438747488267)) (node (lf 65426915254355) (lf 122608834625599) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445950812216) (lf 97866467393556) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570224147) (lf 89620667285532) (lf 5570224147) (lf 5570224147)) (node (lf 7852154901) (lf 774711500119310376) (lf 7852154901) (lf 7852154901)) (node (lf 12987084341976450695200) (lf 516132) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131228) (lf 1098989367538040868) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12550643867) (lf 864791194952532022) (lf 12550643867) (lf 12550643867)) (node (lf 12953542829) (lf 102266124582956) (lf 12953542829) (lf 12953542829)) (node (lf 13282160193960349040680) (lf 15570821224) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178773) (lf 108863999754296) (lf 3178773) (lf 3178773))) (node (node (lf 12953329821) (lf 1117010368419266646) (lf 12953329821) (lf 12953329821)) (node (lf 15637995657) (lf 12483035194) (lf 15637995657) (lf 15637995657)) (node (lf 1657395039200723052) (lf 76974940848136) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260741) (lf 8117540271112959230008) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 8707854095871248138296) (lf 90119)) (node (lf 352291) (lf 119859854573658) (lf 352291) (lf 352291)) (node (lf 14564237449) (lf 9298122885732774887482) (lf 14564237449) (lf 14564237449)) (node (lf 8255348851) (lf 81372987424776) (lf 8255348851) (lf 8255348851))) (node (node (lf 1384585) (lf 3309941) (lf 1384585) (lf 1384585)) (node (lf 90068884532266470469812234) (lf 917520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 47834326425623) (lf 1004379691844468744) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775456473) (lf 118757188632596) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12013707411) (lf 981874339434151964) (lf 12013707411) (lf 12013707411)) (node (lf 1387139474911428628) (lf 774711502401011752) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 942183) (lf 105015708942372) (lf 942183) (lf 942183)) (node (lf 974959) (lf 1062968266563715108) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 107214598307894) (lf 14698111115) (lf 14698111115)) (node (lf 16980074653) (lf 105564659515436) (lf 16980074653) (lf 16980074653)) (node (lf 136904835915945) (lf 16376127604) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375389) (lf 127555697705016) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3277139) (lf 1597587) (lf 1597587)) (node (lf 30239724199943) (lf 85767141687312) (lf 30239724199943) (lf 30239724199943)) (node (lf 1810635) (lf 138551351017536) (lf 1810635) (lf 1810635)) (node (lf 16846315699) (lf 127552476479496) (lf 16846315699) (lf 16846315699))) (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 756690504540028956) (lf 59926403964965) (lf 59926403964965)) (node (lf 1777879) (lf 1004421473286946824) (lf 1777879) (lf 1777879)) (node (lf 9445854496202495295672) (lf 9003056024455457079316) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 3691175955) (lf 11274616867) (lf 3691175955) (lf 3691175955)) (node (lf 135801968418983) (lf 102265856147496) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990851) (lf 12819152934) (lf 1990851) (lf 1990851)) (node (lf 1827007) (lf 134151559610406) (lf 1827007) (lf 1827007))) (node (node (lf 10537361557) (lf 1135014320964337722) (lf 10537361557) (lf 10537361557)) (node (lf 1564855) (lf 9298122878036193493036) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 1004410481391730744) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 129755660517446) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3440993) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 819749693805658128) (lf 1384489) (lf 1384489)) (node (lf 1062970471896088716) (lf 14362214486) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2023543) (lf 1098955282677268492) (lf 2023543) (lf 2023543))) (node (node (lf 774704907278172292) (lf 107214061027344) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403384971407) (lf 864776895597117468) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191345281055680184474) (lf 1004411577950584844) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 13288128548) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416376969) (lf 837764092583575587) (lf 12416376969) (lf 12416376969)) (node (lf 66524816023593) (lf 117659019165736) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638241477) (lf 891817740988891178) (lf 15638241477) (lf 15638241477)) (node (lf 141304157634752) (lf 108863060230186) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 221199) (lf 10939531342) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 119858445107246) (lf 1630403) (lf 1630403)) (node (lf 13429788193594314408036) (lf 1004423676336767044) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326259) (lf 129757136912476) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3195245) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 12482723856) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605361377491) (lf 1135024762163953750) (lf 133605361377491) (lf 133605361377491)) (node (lf 9150697582724241866934) (lf 8560262104693537964044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035172900632860393480) (lf 756690501989851164) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 133603213598867) (lf 9150566931048665137180) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826911) (lf 1004411578487455764) (lf 1826911) (lf 1826911)) (node (lf 139105067245789) (lf 1044936275599491108) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 972878684649324680) (lf 1116999921515298860) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11585104751532957909018) (lf 6715398563727063498796) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16040911047) (lf 13557555274) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 101167015591986) (lf 3326217) (lf 3326217))) (node (node (lf 1564815) (lf 1597536) (lf 1564815) (lf 1564815)) (node (lf 15503909063) (lf 963870383332311094) (lf 15503909063) (lf 15503909063)) (node (lf 7584211023) (lf 1004421478253002834) (lf 7584211023) (lf 7584211023)) (node (lf 3350935) (lf 9003056040948131495986) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 9003074058645175894072) (lf 1106053)) (node (lf 1466531) (lf 13087146080) (lf 1466531) (lf 1466531)) (node (lf 1908873) (lf 1116994970223247418) (lf 1908873) (lf 1908873)) (node (lf 7986896947) (lf 828737101985251336) (lf 7986896947) (lf 7986896947))) (node (node (lf 2885902347) (lf 3424633) (lf 2885902347) (lf 2885902347)) (node (lf 102815948431499) (lf 1117012562409111568) (lf 102815948431499) (lf 102815948431499)) (node (lf 135804116164807) (lf 860280996443275272) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283577) (lf 134150351650836) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013756563) (lf 89620667564060) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 95668786282536) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 122608834625572) (lf 1892581) (lf 1892581)) (node (lf 2105583) (lf 1062977062656868388) (lf 2105583) (lf 2105583))) (node (node (lf 15944730714125) (lf 1135014320695902262) (lf 15944730714125) (lf 15944730714125)) (node (lf 16979959965) (lf 864785693971841068) (lf 16979959965) (lf 16979959965)) (node (lf 15638241449) (lf 882810542271004722) (lf 15638241449) (lf 15638241449)) (node (lf 3522845) (lf 111063828348996) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3178841) (lf 1409359877) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 85769423388688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13624713357) (lf 105560633245760) (lf 13624713357) (lf 13624713357)) (node (lf 8121131123) (lf 8117396129536604045320) (lf 8121131123) (lf 8121131123))) (node (node (lf 9887580933094851559428) (lf 3473791) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11611234445) (lf 9150341751067296202780) (lf 11611234445) (lf 11611234445)) (node (lf 51133398278219) (lf 1098983321566609416) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 891803990382395428) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237139) (lf 92365419511843) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651925142) (lf 837761897184313384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7315726437) (lf 1004410480183771174) (lf 7315726437) (lf 7315726437)) (node (lf 8658067569) (lf 7969822193439333613606) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813397) (lf 12885426211) (lf 10805813397) (lf 10805813397)) (node (lf 1441222253865320504) (lf 1116987273641721900) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040943819) (lf 972882535221231672) (lf 16040943819) (lf 16040943819)) (node (lf 3424553) (lf 127556905664586) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1006706695) (lf 3539297) (lf 1006706695) (lf 1006706695)) (node (lf 31338833174537) (lf 11543085072) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339945998) (lf 14630649946) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896983) (lf 101164465455116) (lf 7986896983) (lf 7986896983))) (node (node (lf 3154255887) (lf 13086867472) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664260750) (lf 864776897878818844) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810525) (lf 1004423672578670604) (lf 1810525) (lf 1810525)) (node (lf 9298289549712696230074) (lf 14764703780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416458901) (lf 107213927071788) (lf 12416458901) (lf 12416458901)) (node (lf 12416639145) (lf 136350717116456) (lf 12416639145) (lf 12416639145)) (node (lf 1099008067021611204) (lf 1004423674591936554) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3219847) (lf 120957688315946) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 136352529055822) (lf 1319067) (lf 1319067)) (node (lf 178127595151426) (lf 138550143057966) (lf 178127595151426) (lf 178127595151426)) (node (lf 13429788193594314358828) (lf 1004413780866187334) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3506485) (lf 134156257230956) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 1116994970222805008) (lf 127554691580040) (lf 127554691580040)) (node (lf 1089990970954113218) (lf 9298276025712291807322) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 9932406804) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1224996691971768328) (lf 878296495806578716) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1089973376418857106) (lf 1116978477548830748) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778319) (lf 1062954525352886292) (lf 778319) (lf 778319)) (node (lf 141304224719085) (lf 1044942872669356068) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946378259) (lf 107214061289518) (lf 1946378259) (lf 1946378259)) (node (lf 16845856947) (lf 783720899605282860) (lf 16845856947) (lf 16845856947)) (node (lf 15503777959) (lf 14496235583) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 115460666966066) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 16912449571) (lf 2214830097) (lf 2214830097)) (node (lf 14564253893) (lf 1116992771199991862) (lf 14564253893) (lf 14564253893)) (node (lf 16040943791) (lf 1004423677678944344) (lf 16040943791) (lf 16040943791)) (node (lf 3473729) (lf 8707755016679445807160) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 8707908145663846449220) (lf 1597573)) (node (lf 3020201989) (lf 136352529055856) (lf 3020201989) (lf 3020201989)) (node (lf 58829979639883) (lf 981890277923471424) (lf 58829979639883) (lf 58829979639883)) (node (lf 111830139851395719213236274) (lf 6789149491433807593480) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 129204361715851) (lf 138546787385360) (lf 129204361715851) (lf 129204361715851)) (node (lf 9076798002144061472918) (lf 1004400582565707784) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185305) (lf 7969885233938512265236) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1220629) (lf 1135014318951071772) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 6863008542915004121128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 122609640030244) (lf 1876131) (lf 1876131)) (node (lf 2056431) (lf 97867675353126) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 963877535123947578) (lf 51129237020685) (lf 51129237020685)) (node (lf 138550948757660) (lf 1116987273641574444) (lf 138550948757660) (lf 138550948757660)) (node (lf 7449976939) (lf 1004418177570586674) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 127556503011396) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 100616656707719) (lf 783718697226534928) (lf 100616656707719) (lf 100616656707719)) (node (lf 1810629) (lf 14630469710) (lf 1810629) (lf 1810629)) (node (lf 13724936103172250681444) (lf 81373255860236) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887652997286160605188) (lf 107213926793251) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 129753983303820) (lf 774704904257503260) (lf 129753983303820) (lf 129753983303820)) (node (lf 51133398212635) (lf 1004393985764278284) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255266875) (lf 1098969576328445988) (lf 8255266875) (lf 8255266875))) (node (node (lf 12282159251) (lf 107213658914856) (lf 12282159251) (lf 12282159251)) (node (lf 4362543159) (lf 8043645199630836695080) (lf 4362543159) (lf 4362543159)) (node (lf 7852630117) (lf 1004421475300212774) (lf 7852630117) (lf 7852630117)) (node (lf 8658034785) (lf 9002839861568947552294) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 105564055797824) (lf 121506572181645) (lf 121506572181645)) (node (lf 17248559289) (lf 102266258800686) (lf 17248559289) (lf 17248559289)) (node (lf 15772246187) (lf 1062972119954849848) (lf 15772246187) (lf 15772246187)) (node (lf 3457325) (lf 127557442535506) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999397) (lf 1135001672419213328) (lf 57728185999397) (lf 57728185999397)) (node (lf 63228026216531) (lf 16643981408) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130791) (lf 120955675049996) (lf 16712130791) (lf 16712130791))) (node (node (lf 5301723143) (lf 119857706909712) (lf 5301723143) (lf 5301723143)) (node (lf 3691405331) (lf 1116978477548552220) (lf 3691405331) (lf 3691405331)) (node (lf 68725987057693) (lf 122605478903828) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558125) (lf 828760191729549348) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14564139157) (lf 963877534184423468) (lf 14564139157) (lf 14564139157)) (node (lf 136902151184553) (lf 9298122875837170237480) (lf 136902151184553) (lf 136902151184553)) (node (lf 7047274535) (lf 12819251250) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 6789203553321033809962) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 14362632278) (lf 1826977) (lf 1826977)) (node (lf 1459221259480481796) (lf 8043645207327418089526) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16980484325) (lf 1062972120894373958) (lf 16980484325) (lf 16980484325)) (node (lf 3506487) (lf 8117396152626348228658) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188959098322862084) (lf 3441009) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1400875) (lf 105559559241744) (lf 1400875) (lf 1400875)) (node (lf 8929206034056095482002) (lf 1135043453861691504) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66527500640313) (lf 1044916484390027284) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 3422724115) (lf 3422724115)) (node (lf 7852204083) (lf 6715389554328785485864) (lf 7852204083) (lf 7852204083)) (node (lf 12987084341976450695256) (lf 122606686879780) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16980549869) (lf 990900775847247908) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107389979) (lf 13087653934) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 819749696624312364) (lf 102816351084699) (lf 102816351084699)) (node (lf 66528037642341) (lf 14765514844) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457297) (lf 129754318340146) (lf 3457297) (lf 3457297))) (node (node (lf 6509830161) (lf 117660831187030) (lf 6509830161) (lf 6509830161)) (node (lf 1908935) (lf 864793390553235514) (lf 1908935) (lf 1908935)) (node (lf 70926084186217) (lf 1099008066416705644) (lf 70926084186217) (lf 70926084186217)) (node (lf 3178821) (lf 8117513249515194957880) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 8707908156658962727000) (lf 1204363)) (node (lf 30239724216359) (lf 756690501989793808) (lf 30239724216359) (lf 30239724216359)) (node (lf 15772377291) (lf 119859653066816) (lf 15772377291) (lf 15772377291)) (node (lf 16443662515) (lf 101164197019656) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 3391869) (lf 11476885643) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 6346436651858344083484) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 189122443157590) (lf 1004410478170505224) (lf 189122443157590) (lf 189122443157590)) (node (lf 9445854497302812360888) (lf 8117513229723985657876) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537312403) (lf 837761900606865448) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669491) (lf 819747497601056808) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892515) (lf 129755190755364) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 118758396592166) (lf 2023647) (lf 2023647))) (node (node (lf 10478164982626875817996) (lf 102265521045562) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516151) (lf 11543642156) (lf 516151) (lf 516151)) (node (lf 7449960523) (lf 1062972119552196658) (lf 7449960523) (lf 7449960523)) (node (lf 3227941) (lf 115462009143366) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 11274616848) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1810573) (lf 16912449614) (lf 1810573) (lf 1810573)) (node (lf 138555110105330) (lf 882782497342259212) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 95118293049477) (lf 107212852920336) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594852366) (lf 100066027552796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357895706) (lf 1004400582834143244) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 990885382684229668) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 1134999473396146216) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023607) (lf 9298023796645367906344) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564517) (lf 12819185706) (lf 7852564517) (lf 7852564517)) (node (lf 8657838145) (lf 9003056034351061729318) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 1116998271643877440) (lf 270363) (lf 270363)) (node (lf 581699) (lf 9298023799943902789678) (lf 581699) (lf 581699)) (node (lf 62129722712109) (lf 1004411581708681284) (lf 62129722712109) (lf 62129722712109)) (node (lf 3457327) (lf 127557845188696) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440740) (lf 12214255632) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12470512453668972421186) (lf 138555109113976) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880247) (lf 6789203536828359393292) (lf 16577880247) (lf 16577880247))) (node (node (lf 95667109314694) (lf 10939662352) (lf 95667109314694) (lf 95667109314694)) (node (lf 92487031319406406267060242) (lf 10469900316) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 14832853149) (lf 860285395295158292) (lf 14832853149) (lf 14832853149)) (node (lf 14020102025499227553884) (lf 1044932977064558628) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14564139145) (lf 107213927219244) (lf 14564139145) (lf 14564139145)) (node (lf 1531963) (lf 1116985074618466344) (lf 1531963) (lf 1531963)) (node (lf 16040927463) (lf 13154902084) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 8117540263416377835562) (lf 3178761) (lf 3178761))) (node (node (lf 1826971) (lf 14631329882) (lf 1826971) (lf 1826971)) (node (lf 47834057990151) (lf 12214599734) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135037413930598572) (lf 1004421477716131914) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3440955) (lf 8117459203021131530290) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11342520455) (lf 3539313) (lf 11342520455) (lf 11342520455)) (node (lf 58827831894059) (lf 6443089936) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106587159) (lf 122609103093823) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445145505848) (lf 101165002326036) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5570256915) (lf 107212853329948) (lf 5570256915) (lf 5570256915)) (node (lf 3825508373) (lf 94569274638376) (lf 3825508373) (lf 3825508373)) (node (lf 12987084341976450662432) (lf 1564708) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056891) (lf 972892974139195428) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 12215148598) (lf 14698127515) (lf 14698127515)) (node (lf 12953542813) (lf 7896044227642150830124) (lf 12953542813) (lf 12953542813)) (node (lf 13282196222757368004648) (lf 15570108511) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227925) (lf 111063023042616) (lf 3227925) (lf 3227925))) (node (node (lf 1581217) (lf 1135024766928781398) (lf 1581217) (lf 1581217)) (node (lf 1777861) (lf 12483166266) (lf 1777861) (lf 1777861)) (node (lf 1657395039200723048) (lf 7231754255613330292744) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3293509) (lf 8560262128882793775160) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 9003002001051137835064) (lf 155655)) (node (lf 417827) (lf 1135026963804553306) (lf 417827) (lf 417827)) (node (lf 15637979273) (lf 102262098362426) (lf 15637979273) (lf 15637979273)) (node (lf 7852679251) (lf 7231790284410349322248) (lf 7852679251) (lf 7852679251))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 16643981328) (lf 102816082665643) (lf 102816082665643)) (node (lf 65426780905495) (lf 105012487553032) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456441) (lf 120956211920916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161191059) (lf 981891931620196380) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460663029796) (lf 9150359772062875484200) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 942187) (lf 122607894986788) (lf 942187) (lf 942187)) (node (lf 115457138689183988937637950) (lf 1098997064119549988) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698373275) (lf 100066497790006) (lf 14698373275) (lf 14698373275)) (node (lf 12953428125) (lf 7896071249239915102252) (lf 12953428125) (lf 12953428125)) (node (lf 15638257833) (lf 16376389748) (lf 15638257833) (lf 15638257833)) (node (lf 3391773) (lf 129754720993336) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 10469212176) (lf 56628540203047) (lf 56628540203047)) (node (lf 1941707) (lf 981890278326222912) (lf 1941707) (lf 1941707)) (node (lf 16309182643) (lf 129751499767816) (lf 16309182643) (lf 16309182643))) (node (node (lf 15944059559947) (lf 3359103) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964941) (lf 92369446043676) (lf 59926403964941) (lf 59926403964941)) (node (lf 16711885015) (lf 1004423672310235144) (lf 16711885015) (lf 16711885015)) (node (lf 2056315) (lf 11140382756) (lf 2056315) (lf 2056315))) (node (node (lf 5838659603) (lf 11275624488) (lf 5838659603) (lf 5838659603)) (node (lf 135801968418967) (lf 7896044225443127574568) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990819) (lf 14966636582) (lf 1990819) (lf 1990819)) (node (lf 9445859000902036996286) (lf 6789203551122010554406) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361549) (lf 105558351282211) (lf 10537361549) (lf 10537361549)) (node (lf 1564847) (lf 981879283209945132) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 1004411580903374904) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 134153707094086) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3473761) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174565) (lf 837764092583575568) (lf 31338833174565) (lf 31338833174565)) (node (lf 61028197556295) (lf 136353804124246) (lf 61028197556295) (lf 61028197556295)) (node (lf 8121147507) (lf 91268860657676) (lf 8121147507) (lf 8121147507))) (node (node (lf 1171471) (lf 102265520603152) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 105563585773596) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029675162) (lf 1004413776973873164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 13556596772) (lf 16846250203) (lf 16846250203))) (node (node (lf 14563860617) (lf 837764093187670060) (lf 14563860617) (lf 14563860617)) (node (lf 106115288719529) (lf 119858042454056) (lf 106115288719529) (lf 106115288719529)) (node (lf 16443613413) (lf 1004411579963850794) (lf 16443613413) (lf 16443613413)) (node (lf 3162371) (lf 111062083518506) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 13087014990) (lf 778267) (lf 778267)) (node (lf 1663171) (lf 11677728814) (lf 1663171) (lf 1663171)) (node (lf 13429734148749317144620) (lf 1062972120760156228) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375413) (lf 134155183489116) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208417415) (lf 3244397) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160329) (lf 963872580610506768) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410953375891) (lf 119854284406874) (lf 120410953375891) (lf 120410953375891)) (node (lf 2039929) (lf 9002983962463372509196) (lf 2039929) (lf 2039929))) (node (node (lf 1224988445433233416) (lf 756694358065217564) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 837769598262853778) (lf 85769423945756) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794719) (lf 1004413777510744084) (lf 794719) (lf 794719)) (node (lf 16980599029) (lf 1062950674377408548) (lf 16980599029) (lf 16980599029))) (node (node (lf 972878685320429704) (lf 1135001672419213347) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11585104751532957843482) (lf 6862972516317008347180) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16040911015) (lf 14966931530) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 107764085456946) (lf 3178765) (lf 3178765))) (node (node (lf 1826959) (lf 1335408) (lf 1826959) (lf 1826959)) (node (lf 14430036103) (lf 100063075106870) (lf 14430036103) (lf 14430036103)) (node (lf 7584210991) (lf 1004423677276291154) (lf 7584210991) (lf 7584210991)) (node (lf 3375425) (lf 7969876246530466807864) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 9002902928456405270596) (lf 1138821)) (node (lf 3020234789) (lf 136352529055840) (lf 3020234789) (lf 3020234789)) (node (lf 15638143113) (lf 1135009369001164858) (lf 15638143113) (lf 15638143113)) (node (lf 8255332435) (lf 882780298319003656) (lf 8255332435) (lf 8255332435))) (node (node (lf 5033517067) (lf 3449251) (lf 5033517067) (lf 5033517067)) (node (lf 129205167038635) (lf 1135026961187029008) (lf 129205167038635) (lf 129205167038635)) (node (lf 9076798002144061571270) (lf 12818907144) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 8560090972305744085012) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14161240211) (lf 107212853608476) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 8043564134837543878696) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925349) (lf 111063492804644) (lf 1925349) (lf 1925349)) (node (lf 2105567) (lf 1099005860212703268) (lf 2105567) (lf 2105567))) (node (node (lf 51129237069837) (lf 102265520767034) (lf 51129237069837) (lf 51129237069837)) (node (lf 105565599924380) (lf 9150449846254446313516) (lf 105565599924380) (lf 105565599924380)) (node (lf 16712016041) (lf 1004410480989077554) (lf 16712016041) (lf 16712016041)) (node (lf 3359007) (lf 115461874925636) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3211609) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 1116978477548142608) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611403) (lf 1116998268757999680) (lf 15906611403) (lf 15906611403)) (node (lf 8389566579) (lf 8560117987306438590472) (lf 8389566579) (lf 8389566579))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15906218155) (lf 9297915703657241051164) (lf 15906218155) (lf 15906218155)) (node (lf 67626206978131) (lf 1099000913752653832) (lf 67626206978131) (lf 67626206978131)) (node (lf 8255332443) (lf 972868784883023908) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237127) (lf 92365419733032) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651826838) (lf 9297996775047603634216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7852597349) (lf 1004411579695415334) (lf 7852597349) (lf 7852597349)) (node (lf 8658067553) (lf 8117396146029278461990) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805813389) (lf 12886237248) (lf 10805813389) (lf 10805813389)) (node (lf 11806492703664705568800) (lf 1135001672419639340) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040943787) (lf 1004421476508172344) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 129755928952906) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1543577607) (lf 3162467) (lf 1543577607) (lf 1543577607)) (node (lf 57728185999399) (lf 963864884028997648) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339913230) (lf 136354072559706) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896951) (lf 107761535320076) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301739535) (lf 1335312) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664227982) (lf 9298023790048298139676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057755) (lf 1062954524816015372) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 15570108452) (lf 2072701) (lf 2072701))) (node (node (lf 14563942549) (lf 11544059948) (lf 14563942549) (lf 14563942549)) (node (lf 136901614297257) (lf 138549740404776) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892455) (lf 1062972119015325738) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 127554758180906) (lf 3227907) (lf 3227907))) (node (node (lf 1319063) (lf 138549404860494) (lf 1319063) (lf 1319063)) (node (lf 178125514752004) (lf 837769592691966006) (lf 178125514752004) (lf 178125514752004)) (node (lf 16980484331) (lf 1004418178912763974) (lf 16980484331) (lf 16980484331)) (node (lf 3359031) (lf 7305739413381651562546) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468488) (lf 1135009369000722448) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 981902380672499858) (lf 136347495825504) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077753) (lf 801722100888141844) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1204243) (lf 878297595318222876) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 1134992876326748188) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827035) (lf 1062972117538930708) (lf 1827035) (lf 1827035)) (node (lf 17249050869) (lf 1062957271447273508) (lf 17249050869) (lf 17249050869))) (node (node (lf 3959660571) (lf 11677319203) (lf 3959660571) (lf 3959660571)) (node (lf 12550758555) (lf 7084369473998944649260) (lf 12550758555) (lf 12550758555)) (node (lf 1908841) (lf 14497079384) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 118759201898546) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 16912769148) (lf 4362346525) (lf 4362346525)) (node (lf 15637995717) (lf 1135007169977909302) (lf 15637995717) (lf 15637995717)) (node (lf 16040911023) (lf 1062972122102333528) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 9002902921859335503928) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 9003074065242245660740) (lf 1138823)) (node (lf 6778363941) (lf 138549404860528) (lf 6778363941) (lf 6778363941)) (node (lf 50033081278475) (lf 105560633098304) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577896691) (lf 8560036922513145774088) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 136347495825424) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 9076798001593970114710) (lf 860288693024784392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 8117459186528457113620) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946329107) (lf 774711505823563816) (lf 1946329107) (lf 1946329107)) (node (lf 93696104730989123407757334) (lf 7084369471799921393704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1925351) (lf 122610042732580) (lf 1925351) (lf 1925351)) (node (lf 2056415) (lf 101166210285606) (lf 2056415) (lf 2056415))) (node (node (lf 10477894764999764770828) (lf 981891933633462330) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 138551351410844) (lf 117659287601196) (lf 138551351410844) (lf 138551351410844)) (node (lf 8255283307) (lf 1004421476105519154) (lf 8255283307) (lf 8255283307)) (node (lf 3522847) (lf 129755526299716) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 819747494782369808) (lf 100617059360903) (lf 100617059360903)) (node (lf 1941701) (lf 786510) (lf 1941701) (lf 1941701)) (node (lf 139104933028083) (lf 9395535884) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95118293049483) (lf 10939383875) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 9297933718055750565916) (lf 1433647) (lf 1433647)) (node (lf 67626072694859) (lf 860280996711710732) (lf 67626072694859) (lf 67626072694859)) (node (lf 8255135803) (lf 11408850980) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 1116985077504344104) (lf 14429642899) (lf 14429642899)) (node (lf 3825655849) (lf 864783493874843688) (lf 3825655849) (lf 3825655849)) (node (lf 7315693637) (lf 1004423674323501094) (lf 7315693637) (lf 7315693637)) (node (lf 8658034753) (lf 8560262118987189125158) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832345237) (lf 105560632983587) (lf 14832345237) (lf 14832345237)) (node (lf 1153027620231119008) (lf 864786791201767470) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9224444023324234301610) (lf 1098983324787834936) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 129756465823826) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (node (lf 57727112224777) (lf 864786790262095888) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618214931) (lf 16912449632) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130775) (lf 127552744914956) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301985295) (lf 119859854393360) (lf 5301985295) (lf 5301985295)) (node (lf 7717969971) (lf 117658213859356) (lf 7717969971) (lf 7717969971)) (node (lf 1567320846287716380) (lf 1004393986301149204) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 68727329366109) (lf 891810587452260388) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416458889) (lf 981879282807103532) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 981877085260431400) (lf 16711688377) (lf 16711688377)) (node (lf 7986798663) (lf 14966734898) (lf 7986798663) (lf 7986798663)) (node (lf 3318163) (lf 8117369126630537445418) (lf 3318163) (lf 3318163))) (node (node (lf 1269911) (lf 14362894422) (lf 1269911) (lf 1269911)) (node (lf 1876165) (lf 9150449851752004452406) (lf 1876165) (lf 1876165)) (node (lf 139104127590573) (lf 1098987173548294214) (lf 139104127590573) (lf 139104127590573)) (node (lf 3522871) (lf 8560118010396182773810) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 105560632983568) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761367) (lf 122606687084582) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 91269397528596) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570207763) (lf 878304192388087836) (lf 5570207763) (lf 5570207763)) (node (lf 3422855189) (lf 6862963506918730334248) (lf 3422855189) (lf 3422855189)) (node (lf 12986944728738600517664) (lf 105014769303588) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16980549853) (lf 1098987168514752548) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537361555) (lf 107214061436974) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109979) (lf 9150404810258172526636) (lf 138001260109979) (lf 138001260109979)) (node (lf 62129454227497) (lf 14967079004) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490065) (lf 134152364916786) (lf 3490065) (lf 3490065))) (node (node (lf 6510092321) (lf 117658683834454) (lf 6510092321) (lf 6510092321)) (node (lf 1630345) (lf 12482887738) (lf 1630345) (lf 1630345)) (node (lf 13577380161132323242088) (lf 5460866824533992112136) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195205) (lf 8707809059874974351416) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 9003074076237361938520) (lf 1335435)) (node (lf 56628003282983) (lf 819740897712504848) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698504331) (lf 12885688384) (lf 14698504331) (lf 14698504331)) (node (lf 16577880275) (lf 107761266884616) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624369291) (lf 3416479) (lf 13624369291) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 6715371533333206204444) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 189124053770326) (lf 1004411577682149384) (lf 189124053770326) (lf 189124053770326)) (node (lf 9445854497302812229816) (lf 8117540251321749930004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10537312389) (lf 864783498371137576) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 9150404808059149271080) (lf 101717107859607) (lf 101717107859607)) (node (lf 1990891) (lf 129757338239012) (lf 1990891) (lf 1990891)) (node (lf 2023615) (lf 120957419880486) (lf 2023615) (lf 2023615))) (node (node (lf 10478164980977407000588) (lf 107214866874426) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516143) (lf 136350985551916) (lf 516143) (lf 516143)) (node (lf 8255266891) (lf 1098983324385181746) (lf 8255266891) (lf 8255266891)) (node (lf 3260709) (lf 118760544075846) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 92365419511824) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1941645) (lf 119853210615886) (lf 1941645) (lf 1941645)) (node (lf 136355885498596) (lf 990868890009763852) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10537246853) (lf 92369915805712) (lf 10537246853) (lf 10537246853)) (node (lf 11142328850567594819598) (lf 819740901605031964) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121510733439131) (lf 860288693293219852) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 11945787428) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659209) (lf 1135014319756378152) (lf 10134659209) (lf 10134659209)) (node (lf 4362543145) (lf 11274928168) (lf 4362543145) (lf 4362543145)) (node (lf 6778560549) (lf 14966669354) (lf 6778560549) (lf 6778560549)) (node (lf 17249050873) (lf 97867943788586) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 1335374) (lf 270359) (lf 270359)) (node (lf 614467) (lf 11677581358) (lf 614467) (lf 614467)) (node (lf 68727060930661) (lf 1004413780731969604) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506479) (lf 129756868477016) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 963870381587218448) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12470404365078690807826) (lf 1117010363385905238) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577781975) (lf 7969822179145682452492) (lf 16577781975) (lf 16577781975))) (node (node (lf 9346855575561) (lf 13087146000) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619585683) (lf 136349911810076) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053766813) (lf 1004400583371014164) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020088513050675347548) (lf 1098976173398310948) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 828750302433935496) (lf 94568939651116) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 67623924883483) (lf 1134999473396383784) (lf 67623924883483) (lf 67623924883483)) (node (lf 16577798375) (lf 14966882372) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 8707836073776157229098) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 786467) (lf 1237135) (lf 1237135)) (node (lf 12027736550504854511682) (lf 12214730806) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1957999) (lf 1004423676739420234) (lf 1957999) (lf 1957999)) (node (lf 3473723) (lf 8117513246216660074546) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 14362001424) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 65426915254343) (lf 122610042732607) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554793) (lf 107762072190996) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5570453523) (lf 10940022812) (lf 5570453523) (lf 5570453523)) (node (lf 7852204069) (lf 7895981175048344272936) (lf 7852204069) (lf 7852204069)) (node (lf 843877) (lf 1826852) (lf 843877) (lf 843877)) (node (lf 1056879) (lf 990907372917112868) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 13087719478) (lf 12550627475) (lf 12550627475)) (node (lf 16980123835) (lf 9150422824656682041388) (lf 16980123835) (lf 16980123835)) (node (lf 13282196226605860044840) (lf 15571083368) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277077) (lf 115461069619256) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 119857706958938) (lf 1335331) (lf 1335331)) (node (lf 1908933) (lf 136351925076026) (lf 1908933) (lf 1908933)) (node (lf 1657395039200706664) (lf 7453115184498247565320) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3342661) (lf 8707836081472738623544) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p35973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef484d503b89be40ea165c3a705950a5e10582968537082c14d429984160a62261c4ef098510861e38420963f083458f432b874a0caa197c3a5065d0cc61d2833088db0f24236437987460de2120c209048108f6104823c84870824121429d84160a72819c09920650b9e10682e685d708341754475879211d2237c3c908dd08ee104823a892f13c424b449589e21252249c4f109250ca61d28328865b0e94196464381b2190a177c20d05dd0ba610682e885db0834176429f84160a7a1f4c3c507d111ce1e48472891f13c4247449189e21242265c4ef0995131e27784c6898b13bc26244c989de132289fc3c5227d44ee1a8913aa26f129489b511b8792446a886c20b221941ce2789072a13f083484f507b874a41ea2e4c2090b91455e2a1863aa2ab018c11f42cd847609042b382cca2a740dc1208563082145460d281e8a29f041c82d90f92199453601d83d2a297150c2c891498a3218ea3d6c88f0f59449e099912702c11f4e44787d2a28f018c0f451458ffa22128a1c063227a08fa352c05f0d49450639382c703d144fe035856d07d144f606d80d9004d0f4e1dd83d2a2770e9432c8131065944e6273873d09f111c61e48470a26f04cc894513582de066a899c1f1109a066c3c6c7f30f1913f627384fca2630e940988328a25f2114446c88f111944b62b18590a2571c2c38986fa88e3189c238512989e2197c1f28494a24f13c481b911d0cbe1252238c11108e144960e681d702bd1ece3f287b2a24707540f1815ea243041c239511fa232447602f8240a23713bc278846ca23315ac2b38726a22f07e40af51158792041c2385113879211c2888c55300a615f403c910f90ba1d8e41f8762a0bf08242b1823c8f6f417c3db475b819a0afa306c5590c1a0c3c285822b0eb6215a886c5b501420a72885c72b0c621b6a167c3a7059d4426298857ca20f0b2c882c5ef0bda14a2881c479093d0f3e1dd83cea2030814044828487ab0a9c1ea50ff87d2104287ec53107a543ee38987090d4543e60998492a1ef0e8c30c861d06f1414e1df85a120a643ca1e8c03707a143d60e681d702c143ce102808f05090f5629b859b077608140448037050a1ebc1ea47fd907e1ff2878c1cd03ae059a3c0c83f0f0143be106812f0212090428c82eaa1db151c37a863aa1d71bdc31e50e98ffe1e0e3f28782a1cf145c28c86cca06f15b481b50e58bce0e7c06682bca1c7227444f887287631cbc1cc81f7076143862f385c30bf5437e39883aea1bb139c39c84faa1b70eec1e8c53707a14366859873f0e4d435e1e284f107d1435634386970e4d434e04782828f8722543e15017a1a614f429c9016a1a73bbc29a8ef082d33b0c1248f1882cb05940e78168a1a3044423a4315873a0c523afc75f0fed40961cc9024a19f00c41e850cd878a01941f450cb863240da864c027207e0b8c19650c78fce431645487b6a18739b41248e768333139c27d81992183210c85fc89f0f0d42f60fe90bb8266059a85cc73909ce179422790b78bfa42d682f8816a1671af435d8528847f082411f5037841240da1dbc3a1076d42c62a186910b2142be0b884bca15b179c2fe50ab8bce087415f50a989ce07dc81284fb214f1fbc424c84b10914296021905b004d428e09881fd0692059a850c6b702ea0d9284fc62702220baa84ec6170a52195431f508b8a16422c2e5509b8ab601641f15099849240a403b90978f361d7e44b875ea12b0414849c04303660482352c06b08211a86352870b0d41424683e879ca11f095c81448678dae172a3a8c75110ce171a846c7490fe9422e4318895109d42260fe8162a10f07e40b15085818a068c0d581e8a1070dbc0f4508187a2172c83fc7f920fb221c4335079835e03123d7d0790f5d400617c9000a0f7198c09e832c9017202c83cc8950fe9086601b8205054614fc10c5077829604fc0f450758a7600ec1ea50738cc604f4249477f90de1dfa838c0b320df202c44a8766a0db19fc3448726a0d707440e782cf0e360cba34ac6bf098d1a1604a80c48b9b1a1434a87268b93158c131831f00ce0902280c5cd0a021722834c14d20cf05040f450658b32172a831c5290be21864393505b820604040f447a58afa416c3d2502f874e0b323d5c20d205d1d6e3ad87aa900f20fc403504ba0961eba830c7070bfa229c82fc8a910e1200644a880a8e931d24400505d9002416e44a8858a0b322543d7505790062032412c13303d11d4e3a9882490b715f43a6c74d10b541562be85050c69200e3a68802a0a71064828c7570f61413e2e5904d9016412e44a886290271cb42fe47a7912e1e9a164c3a705911d5e3ab8812a09322543d250478aaa15f2822c1070241410e423877590f21dd2820c1370276009a81fc139026a009a81ec12f025a009a81dc6bf02fa131a81cc0cd01d540de03582409ea31f64454889a97af0e641d84b1f820a0baa321c7110e1a0a24166463d8c86144431e4b17962e0d0419a833f163d2c5e58b8bd7066e2cea58bc33906862c5a724ce4905523d4281ace371da20a9c75b503384120b0414b50318552396a53fca871506126c53f502f820a1874175502d83f240ae0988166a053080410c502780c6019c0f44e33808604826fbd0271bee00ac0178e329bef409c70180351bed409e0168033007237e2812c1f7075d) (ReplayFast.packedGroup 6 0x1d543d84117822e474291cc57d246f1d343fb52358b7e4442919c21b0ade09c2918c0412282009a917c5430c7d48b60988162a45707dc8c452298a1e147c31f48a585360a5c2da88a4a44f20ac422522590ee17e241ac8351085488e5eb819d24431e2c3f7521f819e03a28fbc16f23ed48763db85faa43705dc0bc80268f271dd43c9521984360cba40cc8351031485e43885faa42b152c31f52098bce033440f88170ef21f044389208a427179c0668841108e43143ba88772413439490480e890db1dbc43652118cb61c9a907c5eb089948363108726a41717ac15e5209854e17ea903c57d240b1d343cd47958fde212427e47578eae1e52901c0cd0bce43ba900c6170c7d47fe06680e8a3fb13548fdc72f09f547e642388770eea210486280cd0bce42b43ad825101d547de3568366a3eb16ac14c482589e220928f9cbd70dba47c644087e8a3df047c08e80268ed302cc2be874d0ed145ee8bd85faa3db16e422251638e72458c8ac51eb8e9a21928f0c0ab23c1470639d91c0a3d3086c13651e785920b3c2f6829ca3cb1e8c3ff51e3a08613f28f0c0cd04ee03a487291dfa18a1dc28eec1df02bd476e14585b6a3b3035c22751d789aa473a8eac6cb0995474e0fe8353076d47460b6819aa39f07c405591592322211c0e2877501d14736098832ca397104c8c3c5e5230d472606691c797ae465407451c58d8a05fc1728378a387179c8e0d19b237f45f42fd48a5830e13223c6c78d114946f60ba86b706cd46ee0ce916d01d112f60ba84bca3730a7c15a51b784ea0ad28dac1d103be05828d9c131065d46c602f823ea35f0a9478951ada2c613ea8d5c563047d46a68ca8bd6a34f05f426451a58bca11328d1c0cf0bca03ac12b85fca12342442e5519183e246428bcc6ad113a179c13b8871218a1f648bc82bca34321ec2fe519f830e1b2c26446ff8e3612522ffc275205d17e62ff86ff0bf146760f884faa33707bc8ccc73b17ad465e0678bd701d646563bb87eea3271cf45eb5191a2b2463e860819ca31b21243df51898e7a46245eb518b82ca04c41ad5189a14e13ea8c3c0cf089946163ba80eaa30745ec2fe518190ee17f28bfc6bf099145f63f8887ca2f745cc27e5179838a0d9a8bbc5e50bf945d627d9173909221ea8b8c5eb057d45be07590e1a1c217f28b6c7750f1145ae3a987faa2d31aac25d50e3a1c61b728b3c1df02cd459627c91638dba45864408842a2bf45648aed04301d5456e1288ecea2a70f4c8a7c7fd0f291ece3d98796a2873e1c7a08f7907aa39328a0c05b00ba07a2893c7550f29447e2a08590a20f07f41db50fd8396215a877c0e90bf643863bc887ca1bf150489650d3819e03aa867cec30a763b4a864c72f09aa13e2857c8770bf542a63f1884ca133044431382eca10b003400c8120a1031b6c29a86dca0f30e9c8a7506b874e450282ac0432109414e1d290c8a0730eec84048b18a5e4152166c209059922be1049152915b0824893460d84061832455c3a7220d22a6104911e833307c40cc48a7805e426244fc2092285227639690e090cf14d44334899873242a244bc03121f9225604790528eb70e7c3ad488f826243ba443c39921bd220e1dd90ce90f31684869484b89d242ba41fc1d320d520de01f9078857b0e7c15e4281840a0a02142c20505090a0e10282828fe707cc81c44fb89ce13ea1efc3bd07bd0f8e1de83e2862f0e7418b422b840608aa114c203045108b6101822c857f0e7c15f42b9873e0ae220cc3bf08310c4e1ce831286c70e6c1b142bb873e0aea13fc20504fd0b7610382dc875f0e641d743ad87320eb21d5c39907550f361dd83cc88c30f0423043e1877a0f8222ec3c108b9117e1e0845e897b13a425e444d89da11323c8c7f30f211fc63f987f08fc71fcc3f147d78fe61f5a3e0c7f30f811de63f987788397212c0e5478b90961e2a40ec84b10391f9642588368eef212c3bb400b8fca002a3d1c7e50f451dbe3f2876e8ecb1f943b247c58fca1f123aac83f0ea91db641f876c904f20fc413487790f221da40dc87910351ef643c87bc8f6b21e43da47cb911e1f2a415c88f1055214e44f88529103227c44e4835913e20d23edc89f0fb51f2644f87c890ab22a442a475991521d62419c8a91065205e45488168fb322a43ec47cf91521f3a437c86f110520f6437883c906321bc418483b910e20ea407c887101d1dae443876a905f225c417484f912a213a3a3c8950e8d208644a88208e0f22b4383487f91621c1a430c8ab0e0d215e457870690ab229c38346b991321ae230ac8810c29214e43f86148b4721842d1450b90a6142a428c8510a15213e427850a8f2f215c285479590aa142a0e5c79503951e4e3c981ca8f231e5c0e5478f8f22072a3acc78f0395002e3ac800a8eab1d54005474f8e9e002a3a5c74b00151d1e3a3800a8f0f07c427384fb1086227c3c3816f0336227435686db108222a43ec82fb06c90d861cd836086cb0e6c1b2436787360d9a25dc4e9097512262758488889713b4225445189da1142227c4ed089d106e1df841a88c70f0423144f989ce13e227ac4e709e913de27384f6a27307dc89c469589de1a5288ec209223943e627890f8a2430f2489050cb8ada432a8acc1f521b9409639e9024a1e7168487950d18c4e434283ac3bb20e942861cd90a0a137)) (q (ReplayFast.packedGroup 6 0xd401e8d2505e20be464184050872326a202cc931a4a1c441d2871f074e017c6eb82431b4636dc2868519080a1a8c31f4c839906375c65f4dc999fa00bc1e94d89992635ea680c0b310da419266ec7b10eda4cca649cd25074a0e9c82f8263192633746828d0119a533766498d25074a0e9c82f826319b9338669282a1268a35746c08d3d08860a8c65c4cdda6c6337467082f71b11337617e8cdc9b1b186c8894c9399fa324c17f83a51a4a0e9c82f82631ab132b60f081d302cd324e1d28d25074e417c13281d304c607849918c931a4a0e941d3905f04c634246d18dc90f560bc46c64c939a4a0e941d3905f04c6099467e9371192e32b43d582f119254dc667e853f074a34941d3905f04ca4dc42b182430096091498c5371807a00c46434cdd85e24d8c66e4d0185e64d8c680536f80620f4c3af80768f6716843d990f2a6d7096401893568f5f1ebc1e95367a0b20a129a2c3a3074a0e9c14c9345052d37ce98587b70eb5366e28f863a99e34d8c6788d091b1a4d9c1788dc91b46151c37a936e99e333c467e4d438c364452678c3a3074200f49b58d9b05ee0bc46f98cf10a8e1bd41c882a1055e0acc81487a10eda0e8c1d0839105420e4c0c5936f1a864ccc65f536f874a0e9c320863d0a320d6411e4dd784c24c3a678cdf3007a4d246eb8cf11b6e4c4c1308cad26db014c98cd35707a537ce1d283a7048a08f4987850d0a32367c6f982571959367e37a86409b374d8c6cf8d9b2632091412b930f19254c6698183a307420a8498c5313874a0e84989536ba6c64da617c8d54a6cf342417c8d8ca6cb014c03c536387460e941d3936185d20b9c28c801904854d7e090838d0c814d7604480aea6b71c641d18723074a0e9c1508ced0a2e16dc1218017052d33b61d183a705420a9414c8d3c999f00bc029935684330e8c1d0902904320bdc1508ccf267233b29acc5b501420a7a9abc7ff0eca01e29aac59b109d4d4e23093518ea6201284bd09720514d3e297866d22214d3627680d70395200e401874a904f209c3d0534b8c26213a9a4c3a5074e4d1e2b6806b04854d1628b801704854b0604592c101654d0e04785a108354d0604580b2a67f100c0b0533d87460e94088862705dd46de05291b6a6770e8c1d39328a3eb0e8c1d391f4a67306cc1c753378c3a0ba299ac86d01654cce04480b2a663186c917532f8f424cb63fe83d2a65706d47195329812a0a5a993c553264b014c1f153238806059a990c55322114c7e0428166a63b184c07f8460a6370e8c1d085cb01661b3c0c58392a6274c4c1ad53198dea0e4298bc4a90d3d4c5630d9120a6271c4438f93118d3a055434d530f874a0e9c986c05f04754c2e2f385faa6130e6c3568854a60f04ac32882d3066a0c5444387cf0fcd4c1639d91c783e6471a981c03d079a47968f29028a603082c10482caa5ff11a424b520d8c4a483297ec64b05a60ce418946dd8d5a1b72925c027227a492a92cc56f24b21042907c0d7241d4bee3a9850aa5f304cc0b0528383ea033c94184fca5ef014401892f580f24bce3af83cea5e3061c36584c6a4e71cbc93952efa32a0eba976c16f0d5a0d92975c66106614ba639784cf09f54b9e0fa921ea5cb19440958316a5af0d5496b52e389aa0672970c7d30fb94b7e3ed8860a5bb13545a752db84a63b3a96cd1610dc14b5e3a183b6a5ab3b4412a8fc8a5a738747c282571d81429604a820b21494b462698c56a31f463c27c52cf8c960c5a806ce5705523b3a5d5ce4d05523b0255bcab7201219c48114ab78cda19d48064ab395662eac2688ab69567133c26a8ab2a2ef15e48bb52cd9d963efc1548e52a5934b2476552cb8b861b82964c2551f794b1e09e8496a58b1aac8d652c38c9219ea085c10f021607a2960c4d308354afe1d1817b03d14af60be841d0991451629d83d3228a18d295dcd3d25730a8c67e52b787e20fbc13652678256499a95ac27723794ace1b392b1a55e2f5a8c9c1f704ee1adc0ba919306ce4abe3ed87e8a47348e41e952ad8b560a6a955c1f7232512f635b84bca553187431f52a783e6439439d90c50fce0eba952c0ab1c6d4a8e35b9268a42f215490b52a1819e07b494fd1fd253b410c074529b825619440e587d506294a6606d8237059d4a5e3a984628f271e4c0745295807e0312942d28503020b9a949c5470c754a46028822aa51f0b240ef8330a50b427c94282e8a51b16cc14e528b8d561b72929d25303354a2617c8e28a50f1c4c32e8663222a131a942c625098d4a0e22692819036211a93fc3290cba0bb293ec2d3214149ee1698364a4e304ac9385279820a0b9a93bc13d092949d60998494a4e713e48b086daa4e313ac1cd865105a60c543eb887ea35b1cbc8d6526fa27a0b3a936c2d31ee949ae1e483c7098949a613b90e524a20d9a933c6510629499620f9263830a1322930c72d03da170c92fc0ab21dd49763c8881ea4b704ac32890fca4b301bc0755257868e0edc922c70b0e1a491292ac78d0339494e3c587e0a4a31f6c3dc50af8b861cbc8ac9163108e1c0c857524f80861a12926c04301891e1e26a8786a4970a24817524985a20cb2921c22f05960b2438d92428eaf113c22685530eae106a923c4250995491611782cf2487077c197524182e60d9291fc0af247b1dbc3ff523b8ffe0f4a8e8c28500a2) (q (ReplayFast.packedGroup 6 0x2cc3b7923a88fb11549cd847d095a35aa257c5ab0bb911f69cd8d6b014a111422a847d09de13c462089d9186a151c04583bf0dea342c32080350a3218746c793db01fe20a4005804b07ba435c6de447d89de30d462580a5088a151c2dc8455011618ac2728531006e0f4c3fa87ff0ff62004410876f107a10149ed85070b3e118c07d80fd08fa135c05686cf0e5e033c0fa86d90c82228c30e8c79039511f62778c4b014a11140c584d50dea4f2222ad39b1bb636fc298803707a61fd441087611bc2151c22a8d1d1b2618746cf44559bbe4e6c6ed8de1006e14c41e987f5078213c425884af09e6310c61b89df08aa115c069847d1bba0fcc6e6855307ba213c3a385e90112168e226881d0b4511f661b84f1188631f4272847d08f2373422583f7103e2a0c65080e10f2113ce9cd8ddb1bbe12c42a383c118fa13c427284cf0dea31244f68c3d08ae034c68886410c7a18746c982f11b521a4c6ee847d08f213cc3c8881f08951d8605291ec89074e6c6bf84f109de10dc1fe840107d6120c6ed8ddd1bbe37849eb8dcd08f2310c6208b97099e13449d6838d15ad120e9cd8d77090637a46518dcf0a5a00ac029860f0ec2203c3b547618ec201e23b5c76b1951183e12b8d148907022c27884e509de12b46258c3513b231045408c4d03ea033c2f28739090631ec6ea8dd1089e166423e847b103e206c20287910e0e204407e860f252d120e1df84e508f2120c63f8def09fa14b42cc8841102e21543078756a7b712b468e4ca9a0fa32a29ecc10505d94f5e1548d109953022c2cc8405083632a41548d149953022c654533d8c3a4cf29eac2a727a74ccc91e90daa7a301642ad83e0905744bc33e478f90561e3a9e7c59910461d4c40787fb0836000c86d406180c2435a838d07108354f3636b8c50a79702940ea81dd09de04540ca81bb095a2b62641c2a719054f262778ae118a2134462b53c78a6e40e29e2c4ef278702842da8420a78304149dfc61d05d9121637b84e288931b3c2714447890a120c224844721f9035600b80c481a7034c06a8746a77b21bc31a53bb86d20e429dcc4f109de4e5a9dbc369071d4ed612492f6a417035c90553b3895218f29d8cc1b2456310a9d7c4f109de133c62053ad89e23122874d0e9023520be41787f6a7571cec2f281f3275346041d753a78e7245648b9d1730bf94b7e35b92df24f94e9639d83aca30346043f653a386fe0a729d0c76526c94e7e0838474a73b13c42779398a737186c88d5399820e11ba9cbc3c921a14e5637c81b709c54e4e662913f19694e46570938f899e2b628f9c7310d5647ca6a2c5371a894e360fe8357076d4e2e897867aa7130d3419753878a624e1633a824f0af94e0e02c8228a703158c960537f8fb60d929bec36922194dee1b4831905cd4de6230800707c54dde35f84c2a6eb146412053738536145c11f5371a40a40a29b1c08b015d4d6e0ad814903d14cf61b482eca65f022c20c53238aa64c6e02983e08833166420c52c78b360a9c88052c18632090295dc5552521488e2a9857c8f4f1e9c3a551e586320baa6fec663258d375e01a802f1bf937268b583d29b77058413381629b6f1cf427d42238406088411191269b471d643f34d898d2643aa692c1ef2445347607f8d1c9a431bdc1c94d1d8c26118a68cc5470c81344e29f803d07a532de3b18cb69a1f166c2e54d098d2618f267bc3af19631fc44494c9b8a1e366a38ccc9b1a4a1c646584cd38e8e1dea38cd33d1a120e8c1d283a707420b9c93c82e9003a334c28f861d053e348467b871907260e440dc82b31b12346436b8d1c8e3334846898d0919a61c641d187250e220e9c1d086cf1b120e3c0dc903b1a321bec2198d0f095a2fe45e282771731362615082b31a3a166c676cced10d6172a692cc9b1a4a14ec6844d758b36171a6a2c3d320fe171a692cce11b0933c61e9916b08c133b63fe907499c30e8c1d29336999f00741734cbf87460e9493c4cb780a201e264dc3a3074a49e466c83a3074a0c0c174861d1b09324e15490289907166c4334405811612b420d4219843235549b18d248433086421c84051b1233f4692824504ae333a202cd891906101467e853320521e643d0879d10021db483e8c93190608642028cfd1b1214cc65c8423086a359464d8d74995302cc2699064993741942cc92c09927360421b82189907320c10c4c8d8e920f82641c3cb19fa34946468cbf196d086610c8c831972323669282a1268a4aea641c40519fa36242998d252692320c12b90290f421d8c3fe8dc926ca36ea641c219080a33f46c485331a4a0e8c1d283a7195240a4649824504aa08ec11e930f1906005c28b8c9b053e0f4c64687ff0ff2166c044876f20fa4c6a654c40519fa362429987a10ffa0f4c6ae42199aba08642028cfd1b1214cc654825723ca3722654c219080a33f46c485331a4a32a48148245199f4c3c6474ca999fa3624299932e992733f46c4853319263494814824519e24c3c654421999fa34941d283a70432017c121851719da33f46c48533192634946788d80843310146ae8d2505424d1467e8d890a660f4c10c8c8d054a10fc65442198ffe1e8c69282a1268a101467e8d890a66324c9a48257199e351467882a5043132de69282a1268a33f465b82a519c132fe221842d26b63382202ccfd005e) (ReplayFast.packedGroup 6 0xbc484a8d909b8b0bfc2844da798f60fb42a985551b321d84349854b0c7e18746c88d9f85ee14226ccc3030a1131ee0aa8cda98ef13c463d913f18ed360e6978d4f84c2017c9604d4d9b2244fc6944d3f89e234cc89f8dce9a6f13c464f913f191534c666d810500ee34ae8498cee99eb13c46d3913f1a5533be278939299c7098488e4cdf8496095c645450989e2142266bc095053532a603b843f1975329e12b8c9090131d944044ca186320ba204bc4ef012e108264cc2050a5a4d52641c2eb06f132066f084ad1bd1311e6238aee80ef01dc67f4c6b89a6276626a8c4a88931b5c31a442b8776320c83f83d081fb0074090407780ee35fc21580fd19de4f1422480350a66276465586b30f421ff44418c6a93b314cc9e28449006a276481487a10ffa0f4c635c4231b8d276612a81511b6903f607e8cda914f014445340fd93b201dc9e2842b089235fc07e82010a6600d427883c11902358c89f8d270aaa092c81487990f42108c9968c6a99030f042cd8553084610946af8d7720720f4c36b87f507aa361c427835d2782184c6ab4c7d8ffe1dbc9ae4c6b8b36416442792c70c26181c1ae8d8f2782372a623cc6b09a231c24ecc07713ab4f1469f444985520a8c6a7442b80ee4f1421582a31a7d10ae01a8d7f0a6611243ff83d30855112627780770b52108400e8087001e00d46bf85330ede1e8c05990290d66062c12a844919b6054464844498242338a215c0770856357a03bc07719b633fc45180351afe14cc6b38d83055227542cc808b0891275664986b304aa32440a88d5a914713bc9ca4897a40e40a23ced23707a5112627787a10f3a1db483e80b30b96062c22446b38a66423a307c533205112160db84ef090917a656f80ab150d168e2d5829c8a1315542a9850799ea44fc686445b83ee1cf41d790a7227101de03b8cda88ab115466f445789e215542a98cd7227e339222ac2f919a9064e0c98c4e87bb116c0c9cc5509a22b7a03bc4551aee01dc0c983fd0e1e1c7434d87170e1e13bc6278c55099e317421b86fa832735dc22a807703264e741fe84f109de0f744518df087bb35fc38b870f09de19b46f284ad086e1bec9e68dee832735fc6f183dd032619bc3368da902aa37721eec70f0e3a4c420c9c19307fa37720c9d39d1bb613c41f58dcd01f711e462340779aee11546bf8077273a357c1dd8531006e03ec0c98ddb1bc6181c1e987f507ba213c1008d1087bb13c42aa85531a6244fc6e64193806e35fc29883bb273a13c41ee8193112e1ffc3b2860f26ca373c89f92f71a650f7601b840510160f4a0c9d39d0816328a07dc0fb01fb4e746b540fb8a0e35dc03b8d5f006e35fc29884e507a61fd43ff874910421dbc4ea8c7d190232841ee84630012001c07d80fd08ae17a4056819301be4dbc12b8d108327497422640ad806e064c07080ac88af4c8c64c43dd806e14c41e987f50e9213c41ee93231b9a44fc698825125ed0f7635980370a620f4c3fa88210e921ffc28483bb13b2115c1ee80d30112168a4ecc9d919330fcc6e643dd89e2115c1ee800b1b9a014489f8d308b4702942d14c81881601da2d1c5e9088a16e42d149d98a0e140c9bc43dd88ae0f743a349d59aee115403b8d5f006e35fc29883d30fea208428384ad08c6001c4ea8d2313b2102c65749d98ffe1d9401b8c8093ab141c6bb80771abe00dc6bf853107a61fd441084ad08c6001c4ea840b193213bc4ec4c998a620f4c3ff87650cde055464c8c8184ae01e263fc0cf03ea27b68f180ea93ab35dc03b84ad09de27544ecc4a9189d27566bf866f0ed70554683459d89e215542a98d2d227e36f203bcd7708aa35fc387871d0d3601dc6df8dcb1b8619b422d84ad273a370222dc4ef189d08a625a84b321f901de38e84550e1e1a6c6bb8d7f0a6200dc1e987ff0eca01dc22d866f0cda36bc1148151194a09440288ca5006e01e2114c4f11a6a44fc114445b8ed6116a241c4f11a6a44fc6e840779afe01dc2aa85530ec101de6bf8df1006e14c41e987f51002378c24187f70e9a1ffc3b283bb0e3a1c3c34d845b0ce619ac33a8db913aa13cc28c807707b608a60a8841080ef32048248d7f09ca1d846ec8203109e16842ce859f10fe1f0486b83f7009632bc128857b00ee439411449d59be213c427788a39bd612b4625849b18811dae01b853109de14142aa85530ec20f4c6278c550ff6133c9de476189e234ec89f8dd888b7116c6f1939d09de37ac2568c4e89e713c4277939e890713c427785070c0210149cf8dea88b700dc29884ef07a61fd43fd886f08b6313c62a84cf09a218d462e8adf0c021824303838527b2365222dc531077613c427783c921a2041c23a86010a3e144431a86cf0dae116c10082f9109e36746c985a11a8211f615785dc88b714c41dd8d111a3e340c103884f0b4217741578cf888ab02946bf8cdb0906115423e8dc5088a00dc298939b1bce022c1e987f51002208422d841b1a3a16846cc8d4d06d24f0222dc4f30a8e35fc298939b1bce0efc278876b13ae30cc4ea84150ec203fc22d8d99109e18742a786410b9e14a23b0c8212736379c387871d0e8e11843b086131ba6366402980590f564aa46538d3708160c64351476b88ae1d1c3b08dd308f2014c6f6840b194d1d86278913f1a6e0fdc0288ca689e7080468d44b1806e)))) (q (q (ReplayFast.packedGroup 6 0x3f2293bc72d259549760f892e2a3871cec8e151c983e64722454d30f115136ce2ae8db299e307d467844b989a212e2649c035192548ee298914ca40f15549c351fd806e0f4a8f6d3af2759478e29b9064a3130e7c9a6515389a24b4289cc1f323fd448e0fa9188a1570e7c8554283854e0a0a11ac13904691ace01786b2a213094495d50d782624e226ebc03d1bad434632d92fea127137495e508f83e247f21e8c3bb07a121e61028878a07713bc81d503987220e5c0bd8378a01f14c444142838112166c1414fe58a760f4a7edd1e7052d3a960db81209d1f149c2929041004e0f9c24a4deda0b604826f3c66324ed377e2ae855f0e4d376e32583149ba713ec940844e9ba305f42634db58d8636d26e2c1d7039e06ea6dac17d08ca137426345ad8b5a10826d9c5a50a8214a26d4c7230e3613c409d84951b4f01940f44235846a0cba6cfc06f25a6362e12c92da9a9b0eac863875a9a97352c7f283031d1d352e17c82f71d4934de80782f91fb534c610c8249191d34a688c90270481346e90682ec836b126c0da483b89ae20ec4114d0785a60c22678c0cd253a456244cc73d113133362e1872d0bf532a606785e5089d329e04a829c98f31c3438a86fa98ef1cfc34d49d38e864e32284c5e5274d12e60b8845e88eb07c40cd445f83e206720dac735258503ee18182fb1a05015e6538057273603ec0da8ccb1bca10d42b780771bda4f2c2118ddc836b06d407d80570ade117c08a8077086a333222fc057086a336c6538057036a0f2c3c78d311a3506d628280fb00ae15bc22f8479099a13c40ea81dd08ea2b5c0dd811500ee06d42568423198d11d623c84f1036a1344621445f81f6015c9cd8ca70ade332403b840118ed06d627884ef08f2310207dc43900af329c28283bd009a15bc6cf853100ae01dc66d8ca9273a03ec0da8ccb1a2e37bc6f28d97040200f430991530b26166404b8ddc836b03ec2b7805719b64e7403b8d9f0a6214140da8cbd199232cc30980ff08f200f467841b581f615bc02b8cdb273a329c2828ca91b3e14c41de83db009a104421481b508be080401e83d30fea1ffc3fb87a30e9a054423a8da704aa36ac6d48d8b1b6a16649a544758e1e07541229029076e0a8499c445f877a340c68a8d1f1a22081c23c861301fe166469b43df88f24c720dac71703ba0de40ccc1b3012a0ab492640fb8ade015c66d8ca7195201dc6cf8d270f564f0418c83df01f614c40268cb3198200f412a8675247103ee2828ca71b3e15bc02b80771952336c9e08d270f560c649ce83df0a620134278842901f6341c6d58db51b5200f423c859907a61fd43fd8749100220c41f19103093a0014339841b095a12e46d98199036a2b5a07dc5050ade329c6cf805719b632a49ce8d270f560c649e083df0e3a1c3c35184f10cea117c07d8d1488bf19d4298804d007a095491c43df8a62345c6f78daf007a09541e987ff0f4640a415283691a95015e02b8ca707be365c17b8d1687bf349c6948ca71a2e0bf42848dae81a70d240b14057994e04540f181d502c64e6c6938d9f0076141429883d30ffe1e0c23a8d290ff620c43fa88210e920ef402684f109ca35ac23c80f707be0f8c24e845f08c22b5c4e980d300ae184c268850918f235326d3c04d09e244245a2cb4509362d2223ac18b023603bc07b80f508ea36946ca447589e213bc30d84749a53329c28283db1a51369630e91e49b3f329c28283db0ade10446cf8d311a15367e6538dc30a0a336c685939d1b8211e428283db0ade10446e1870f09e21c742b781510d46369433a8255010a2d4a6ccc61d0c75360e9c88ada994f329c1fe8d5e9a9f14c49b64ca79b06055466d8505007614c41e987ff0eca33fc2058ca71a9d360e6c18d5b04aa33fa6c1c5051b06336c67f82fd1ab5360e2988d83079a1ffc3b2840b191200c49b24d838a6200f41e987ff0eca054c6a7d3651921353608d91030ce605c40f88759108213ea69bd2fb08c1142602f826106324b0428c82e906321c940f385089a631c940f3830305fa0bdc6988d3b1b72368402f82610aa30c6496085190aa134c617b82fd080234b46d28d8f04c2187439081e700be0c6411d82e906d240ba695cd2305ee3682694c56f0821141e278850698f710e42084c77822a1e3e0f181d502c11d8608281208b3b0c641ad45058a0a358a2a8c2e90a130da4166450589e244fc693448383664932026c54f0aaa154c0268d3700c2141466d850900f6120c0a88cf48a13153c2aa8553009a34dc03085050a12374467a450980c2360a282c5550aa6013469b854f1a5e142417b82fd00f6353c67a404d8aa61554026807b1b3e153c2aa85530a0a34bc86b80190ade01dc6958cda8a0b154c278913f1ac5120e178850888af0064175404d809a126403781e303aa115c08a816088af15bc2aa85531a6101362a98555090634a463d85530aaa01346cc876080f713c46a6404d8aa615542418d2902aa115c6d3859d006231dc2a884ff0a0a13949cd8d3f01ee0f4c3fa87ff10421e0c3b2846108c6046c0b8804d04ae1422026c07b00f207b4027804d0f1e1222694c5530aaa078c278871d19ea37143b08dd319b614241788dd1227e0cbc3d58d289ba701bc08a91229b4f154c2aa83ed1b4e33d46e882fd0a1137462a985550ade01dc66d8cef0a12) (ReplayFast.packedGroup 6 0x45f42fb4eada3323aae8be949e9c5f38dc73681951d99385e02c91269c2b01440298eac9c27094c7094e118a7a3f32706c533204538267558e151c2238241278e0c9c2b385412a82471c2d385670a8e2e9d573aac12c824d04a63ac2755cf311d5609447724f3184ae092479854c58a6e14c478650158a6614e429f9014a987159c11f4e1584963852867d0cf0a7a14fc7cc54c1854a39e2a5dcf4b054a3efa712d15b1c4a52ec705515ba982456c75354c184ae092479054bf9c4a095470554bd8fea200420d54bb84ae092c7094e199c4e382c1528e18a973388478e82491d95117e0f8845ea96f388476582571f79515e1619456a96b16647a354b3a07a059a3d3c0f70f4d3c6e02980511e3551d631394749c0f00e470354b18a6e405aa57cfc11d960bfc7c054ad9d9e3d3c1528fc8a9573d0c1528ec29e8b3b141528f44a9531ce48b951818e7646048cd4d2582de3492a53c7230e42042e085846e88eb05c42688474a94b1cec1d754a39f22528694b8ecaa93f1cec2fd549d9f023ef43378fc0a9371ce48bd549983ee525e39e84fd214e4aaaa4ac78b032d17de39d85f6a92745f48cc5491878a0f0c208548f8d5605c426984baa3ef041c31450a9a11e42a48fb548d810209caa45c5471b3152263e58d068e971d343a5538b8e6a4e2aa43c63125f71cd424d92fb036952160eb81df014640f2a36d46d05691f463e88ddaa8db1c8c39085af053e51b404c81e88faf0e6c325833905a621fc3eb87e32907376c0e1c1c306c952061b482b4a8ff02141345161a2c2442a658ccb1272551f61708392a6ff42646fe422b80b208aa3e8d37f0fa144a6894852890bf1e0c42f4bc1819e03345e0547b8c621cac0f98341110e32c49615479899e2b22a3bc1f709f9175e2eb8528a89f09cc135807d0485451e3918721289e451c121482b8e6a192424d882aa8eb044423954738c622a229e5c1ef2795425e84b807894bf192452f54718b32422aa37c8770fbd4fd6391872102124fd2a36c09d1855519630e82ea985b1cd439b8c2ca7971cdc9e5544f80ce513a615c5af053d2b3e28694648fd32b3c2688c2a8f931f243f45053846a414aa35c20b056951a687f85650821519e0828e32a8cb143c2f854638a6e4dbaa30c1ef287a48840cb544f8e461c54390870d289d517e049809103d1517602280c4a7ef1c8c39082c3058a4fda841c7230e42510ca069082a8b7003400780dca8b304341b582e6a8af16bc14d545585a6499aa29c09d03d151462529274a89f4464121544d894a42eaa25c13d28520cc2a24c1d906f14b7e2b792de86c30b4c1b0544782e2072a0cdc6ab09a605c40cd540f8c621cd4a0754459ea249f2a21c5af05314a3e1058209041a4a3aa20c81d0fdd50fe082932aa87b07bc1d7543b894a43e2a1cc4650c5150de0fa84fc8f1b146428f85f08337066c3c6910a82730cb41958139047d50d63ec927ca86716942ee543184120834195542f87e641caa07d40f09f150b62ae8590a4a74bb40b79252a2671cec899406d846201b2a0fc70d0e36163ca0f542b87920f142475429841a0f243138528a4af0d1c92b822f107d509e4b189650a5125764ad895d0a515096386871b0266129c34d861b092502d619e80b4a8471adc0ba84baa843186c31f541f86b212a4351541d82fa06eaa0dc08504e5506606e81e8a82318c439a9410a82f07c4511541589b61322a09c631169d504627a940f908a210c44688810cf61c04885445f88be13da9fec49527fa123aa06c0990535502e3188bcaa8131f4c18a540782fa137426444df89be469aa02c3690531500e3bb87e0a8031cd427e53ff827a0cc296cc7350c62135496c908ea4ef18c493b52df80de09b2899c39d25bd3b7689984fa9ceb1cd45b04d4b9a9639d476e8f0e88bf430422f4edd85f60c0c76e53fd826e11ca9fdc4c909860604889488b9102222a9fcc73909f939d66a58e74a7ef479c0f453f5821a07a29f9d05922014fc609e832ea73f152c22253838ab64e0a945c10d273d49560f78886834305c492a928a833f067c0de81a0a7df274c31e53ed86ae18f293bc4d5211e458493b47878e5e1e1a9f5d13f219a0b229f4c70d23a54f9e0338240a7cb05140f448078126201a9f1cca706fa1a129f0d09906614f7e0bc818307294f7626d86faa7af061c1bc53cd80d608fa9c3c067270d4f2e1d78cb10cf94ef6610879518a54e2e318938b09f94ebe3188c5aa3cf07648f382c8a75b061c0be8394a73f0dac176539585a6376a9c9c72b0c6219ea06ac00d01a94e461eb854ca69b4d345bb8335171d4e361b48ca69d530bec75453898ec61ec2403c1a701891ea63d4880721354e1e18f8240a6f300c49e3479583ee1e529b6c74907c54d760168e0ea3cf0dbc04e91e6a6ab0dbc14e534d86720d045b7534b86fe0bb23cac73d0f2a4092996c0372647155491c501f8cde407a988cba10c622e7a987c01d018920ae41584fca60708bc86b40b58c9619f2058c0b5000602c297fc75f11054bee89784fca5c70b0c2f852db82120baa968c00901654b2e0f892ba88af0c6422b92c0a58b0b0c14c52bd82ee044a91cc53124711ece1df87b2a4974c04925529b89d64a6a829c52520a53a3e32d8e8e9a9b07cc6a644498a6a112295dc4cf25894a5e29f93029be7179c6f95281a01a)) (q (ReplayFast.packedGroup 6 0x3c1a80ed01f203948163a19204980f05cc603558183f253fc0b1557f8ad2195c1f4523f87a200dc91f557d8cae124aabcc5ab2af14ab615792ac88d30f141f28137092611a42944f2f8aaa3cbaabdc2b7279955e62d1829901320b3aabbc1330cae129c249557583e2134427d55738ac655c2158c5ab0562329aa00c1f5280155c609893e6a7ff198c9ff556f9eee0bdc7464cdd99ba4b1aab6cfcd1cb60a9c7a9556b83fa53baab4c6c906f14b86169927d25c2499a9c2c5552709559e028956688b3014c1e087490e8e116499347c78f8e44faab3c24d00f15596120905f00c640baab1c3c100a611e4005882908c155862a58640aabf12a42bd5447819e07bc1cc84ed294a4eac3f794472abd546632c9518aabf1fb443b87ef103a1ddc39d81f32a361794067852d089a03a42cc80ab014e172c826841aa35307cc05591a8aabb4654073419d82de06729bfd37f20f520d60f884d121ba20d425d555b8a1e147c32055338c36190299cc3a307420acc99c521189e248428a8d05b0242050c8a8514f8c26453a076c0412a65039e07381c101d9542e39987eb0fda223443b950b0cf955660e981e102c1555e0679304aaab1c041b255539e7e0a9475f41a18b860682aa8c2fb1da5553e7c6911e852f335407d8d2282730a5c14c801d0271553628685190c81514e14b809928a5552e10e80cd0bce1d6c8ef80eaa907091c1248e1c9c27384c78b52058696196435151e18bce422639c91732a21385e39c92132a21376e0f691e08273145c28f82ed027122262c2858b0a51217e28b850f0b211f5e28d85130b211f3e28e85150b211f1e83990368efb379c9e693f08ea30d0431883088af702140b244638676087478b4363840a02243a343138406385a0e4c479264d071e3038462837b14cc12b86b3240a488a0b9c33905a6192c356872b0c621f3c3e388891136341c18386790db200e429681bd0fba4bb41b28363038e05cc2cd82a50fae17cc08d87510ef906f631886ad0e560b4c19c87cf11361b6436d864b111219e429687c71a0e4e4c24c8307007204540e181bd110e1f4c1898ddb0496155409181c9024a1f5c2f9857b16b6307c1a990888af7135408d885f0af506f619c82d303791f3e3e787d929055226a4487dca4e713540f89272aa93544485394a4aa8f195c2475545874e17bc393518f83e2463aaa1c61b21f155060208120aa770614a9d553f826654f60fc8160aa77060401351d5830e4752a9cc4db09851b0e36186c70a5154de2af865b0a5154d6410882c900b20c44025533820e009a894c3c307ae44a2046d059011a0a140b987468837166420d536b80a24daa913c4a72a0d12269fc9227091154c626a9122aa5f0e9432c8726aa5b083c2e18ee6a04f409c121552b8cbe1252946c371251954a690682e88c4727c431889ea8c3f188c30f8726aa4f196c3938623092d54962b182409117222c8854f519ea21b6aa91c6190c2e1c9aa90c1ed0156067292fc6c106f145c60f6925e9b5f035c8b84dad9b5e36b40f4551f8bd608743ad551d8caa194c29445d78ba2175aa8dc5e50bf54bbe0f992eeaa330d448d952efa5de03aaa8bc6592605545616a8314aa1f160ca8755138d7e1aec38984a318ee18e49fe83e52165544639c943699ef1cd41a08cf70369543e2c490b2a1571cfc37d47b78af21ccc06690ad0f6e42aaa86c733286e2114423888d10ee19dca85c7050bf9542631b8c76aa0f195c24a5271866a49c279bcf371ffb3ff412a824f1d4d54162b48726aa07504c5a65501a1ea06eaa7fc11f023a0e9c89e81e902f247baa7ed301004e44f402f82cea9f707cc756406d80fa01b2a7cc3c707861112a7bc34d205953d60f98bd6a9e7177422254f1a5de03a2a77c13102bd366e2a38d9b0bb953b630d846ca9d7179c42a51a9a35203b29f0c1f325de03927c6c50d0a2e177279bcf851e6e3b023e8cf8f095a3e320d0c1ed015606820dfc5a70bb906f60df81bd0fa1070e3f587e70fa61f640e18314827b04f46f39073279a4f82959c13106611ee613b873b0bce1ee415e81c1038a4aca3dcc7b9218a1f6c3f38367037a466202bc0571afd46fe39d91bf075953a62a085170b4e43542c854db878a536aa73c2c32985539639c872f1861538e6338c7109a62b9aa70ce5705463d3aa6fc02d07a5460e2d79182a98b14fca6254b18b7252c2616c733185947662f591d8a58b16bc96254dd80623f92649c5391925137e35f84dea7e3198c9f853cd8ada4f32868c13721a1424e3639092845313a4114444789da111a87fd49121fd51a6a489468a95352a49fc4ffd9e42091c7674f2d9ffa3b841258f2c9e6f092c78b4eaf9e6e09541278eae9e6f3c0c1238f36a9b7159429454d98e6a13e279ad07f079931f601b8c7d07a53ba679a824b1dd140d6a4e86710cea3f2a724d0351e6239241518e58a9af092c79154d596e608745b554d38f5a1faaa25d44b20e553462ae85f0a99f3b2c7de824b1e39533660f8ac709a23072a65cecb1f820c0c74254c98af23152a61c05f2985408604f84c103113ce68108f0b04963ce2723ce570496391aa63c1ef1d552ca60b8816f16514b8e2b3823c8bef17dca5251758e7245d42fd4eab9d5652928c1c56725c5408e0fb91829e6340d41528e489dcb3f2471382571da13ac62b285f08bef) (q (ReplayFast.packedGroup 6 0x23ac4e989110fae240c2bc8e250dee05446a54903922a23ac48785250a2624443eb863b0af218c47e548ed86a613340108521002a240c48a837f07121be414e88ed13230314724490392160f240fe83b725ae1c2c48883392822126424d90f91205241e39988f2916b125c4d888b5090d23ce06785e50af245ba45ac8d1116a241c47949558bba39224a1c3210481241e2898521070e17742928025004214840dc837d053a0bb4724889b128523ce292802511e6241c1bd82ed1135241e4878915099a23b4857890a916b1d041c588f303fa568a41ac8350716244241ac525004a0e2c479934b2275125e4d88487106a125a3eac58f2921125e24b837b11a21f5406789d11322274c45a817313991f5624b837b11a213343ea88b58a4a0094176897f113707f41a481312b260cb23eac8b506f60f1c1e4839d0faa05ac0b8816f132e26944c884cb13a61a9c4d0872b0c96442c44d88550bca267a45ac4e709da271a3eac37b03da2554426889313a61f54091812b120e22d44e98173211e283a483c3c5079226944d089950672192c9c9849909211f561ce81cb0faa1f844c9890714360ce49ca4955873a0dec0f687910256255445a49598e360b2a4aac9d32b6a26540b989fa916b56d44fe449791a207b429285130a42146c1e283c9116a25344b584ed019e281492b8943073a2574847884112b21d64091812b23a62554385849692b30f1c1e4817102de25648ea8948940b234445a896b099a149428985210a36257448c894d019e07b41e183c5211e211c3ba89610a1215e492c84a912c922d646880ab0316008400a80c503da133428985210bba22d472c85c313a2033c0748775108e456450948b58156272c50c92a1141906865068a1314021cb40d048359362121c46b88d10e82474c36784cd06fe441c26d883512c228144e580ab25ce45b425c483589ce07b41dc8739239e456445a894d12b2252448c8841019e179428481710d6e0e6c42a91750aee15cc40c88350c1651c2883c1ed0a4a144c290851b12ba271c4cd80ab019e05bc8dd48fd8e82441a46bc3891361121e24388d0917b22f4ad788d6890f26c447e84869e173c2c507873914293c2e39987351419282682192e6927f144c29085dd12a224ac4f4897f13e20cdca9648fd8a260e2c49f95af0a4a190447e49c382aa104249fc38b13a6188a47ec3c707923ec47e38fb9095a2772243c9b10042005424380a5018a0dec47e89c31e1628241c48edb13a624fa8c8c5250a26190276dcedb142524fe3eb893f1432286c2bc8fc2941356f45044f0b855a3c2a504c1ed141206744cd92a1132128260f68789217e1dd4421908f243e271a4e1c37b014a270c5049191071226928c8d08f108642fc92e84b92b7d282692b816f0f0e282426884b923221e143ec927d131128261e383c9071228248e987090985270e92b81ed06f602944cd89850712284cadd819d0f0a1f64483c2d325d923f60108015090e031447e837b24ae23cc47b8907071205cc48a48fd890e029447e890f0bca23ac485873925ce1ddc43d85fd0af2241e4e98910890f53e44838487122a23f42dc890f0bca1cb42fd887b1092242c0fa95b909f5121e0f6890729f216e428985210bba0dec1578f0b2b82270c2434f0b878e0f2493584c303b21c54817448783da0f141e489c71426266c27680cf0bca1cb41cd816f0bf621ec438881d03964c2465481230c8a121cad849c39e16274495d89c29e1717948ba84d51db71344504498d9e163b6c17a8ee2920f2634a7c85db2b86149401286f52696241cae38950ab933dc47e382f91d99571e05595c59cb6392c17c8e36920f0f1c1e488ed11d6241c1078ecd1d8e12b476455c3878e0f249bb55bf932e05ac93554458bca526a4c6c3c3078e11144c685130a4256fa4c6c98d06f6511448795c1933e28643c38a0ca88b176ca7c498da4ae0f0c1e39445088a57042ed8915131a07b44e9835314360ce450980852b6a09cc4fe856f10555706289852129f256fe2ee94f38e82474aa22c5130a420f0c1e386cf29e60f0c1e383c9088a16e4add944524d6130c0ec8715055e40baa22c37b0e5a495cadf81ed2b8228044cd8985288a1b72ae0c4fb1086220436e92bb132d56fe485890703ea4aeaaddc37b2b7556f6ade84d309aa2802adec90b099e241aaddd2572b76242c47b88f3099e05cc483891124d6073496b55bb89a61354500899b130a49ac0b981cd25ae283aadcc90109aa2792425c7470eba01e240cd1a51032212aadbc133092156d61e283c92b6704cc2528490aa730f1c1e486bf2a7156c624b89f4ab5f05f493551dfa5ce477c90555ad819e2702ad5c97f1bfa275aad4c0c312a1569e9df9099021a1a52916c3512459569626e81baa57f07e495f55a386920edaa0ec1f92839568630f8472a75b4eb41b990e6ab3f4d64222559da0ee06eaacdcaa1155e05cc54f559983e2134476e51ad89aa07c48d655978b660dc414f544b8b4a169c3935419a8be50621f2c3e50cc6512aacac5d90ba614a2ac9c70b076d564688285290b5640baac7c7090c51563639f86a2ab17134422d5589a51a0ed43935587a7fe0444839558589b61a52abec1372af95316351873f0c81405630d84729ddf1c6c38686a29ddb4054a628eef0a5a3bb2ac1c6370c7214a280fcf030cde) (ReplayFast.packedGroup 6 0x3b041518e4c83430b5c29285130a42146c4ae88db0342242a48ac1f522b920a639794f5214e50da1e1c4eb09d227ca00ac499105227944eb849b13d60f0c480898909a200540f8849913e21f54397892b13d248acaba88d105aa47e44ba401593ae12643ea892b0e7e24546bb83c30a4a009400a812112a21b044e589c705d60d4432c952f0d46177c46889e90ade4e9a4e5c915078a0f244e584791d3a0bdc77f49cb9d2e0bdc77a49c7922a0f141e48fdf08f23f724a8c525004a0bb44c9913b12fe04ac328927d05a625424c4c1f11312275c48a8499078e0f244ee91d52b86130c4c989f112220d5c1a889b1260e25fa4c4c9152322570c4ee4951866e50243ee43c393120f0c4eb48c5867e22621e1c9150a4a00942898521118a0f0c0d9913b29f20bb41c283810bb9231624c81f9245a0f0e24c8525004a25fc3ea892b07860e141c6899305da2544169820f11890f0e48a89e52b5e27744f884cf0d5627a41e1916311a10f0e1e183c70b72170cad48444931326244eb49a58bca3ab24c4c98913c9268612082ce933f0a844cbcec1252e3de24cad10308f203fc309953508c1262624d89ea8fab02143ea4979894225b641783ce92d70d64aaf49658e624bba48ac9e9122a2794266849907860f14208806f11a207d48ac88470eea56b40754915922a27924b0c2b506f60a7a4a6c73b0bf924662f289c6922b15bc26688d10a122702481c78b08e9235e0b8959891a7240446889e9239e448c46b8950919b092470d45a1811600d429f82a30b420f4c9b387f4918b0f141e48ed908f23b5a414c3c5079256da3e2c7c51d95208ea5d8eca8f8b3d2c1518e528f3b0774393463b807a14fc41143b98552397a10bc7c505a219dc292851307860f141dc8215041e085c17b82f91052231446686f71d263a4474a863b0d223a843ce9320918b02d448181511d4520a61dc82f70cee085c10a87c5118a20a41e183c707923f9c7f98ff110463fea462c3c707923a6474d89191d3d20a60a880b4904737249ed43b987923bf430987c51dc2081c05a882307723c1c17d88d287730f1477983c71df20f0c77586770542149428985210772233437b8e730c761a4478185310aa648ec3fa884f0b32177478248239e02231448a47c58cee0a84010852107860f1c1e482f305e239cc7758ef91dfa03fc30988cd1e0223149ed882910464f3c3e2880f1e0a4d0c75d92ad053a0b541ae833505b9252616a89749017202c997493f9412544248cc4ad122b2774ae195af2b7227c2470c9d3136119de76588e10cee0e344a846778a4a144c32080b5078a0f2433b8145092225444f889e513ae0e1c1c088d11362264c0fa947b260e27ac1a8897e91c33b2c292851311c2190448089f10cee0ccc46881ed13ca56e4a07879513d60d5c4d848e19d9654e4470867713ba25444808333071226c4ac589e491c302d429280250a2600841e183c70dea1bdc31f8445252a0e0c176913b016a006c28d8085081a0904a67892a8cef149401283c3078e238417f82f11fc6406480982ed1a260d741b487f50cee3d82470c525004a0f0c1e389031fce0bb4689835d06d21fd482c88e0920740047e948e19fe243cc7ac48df86a20baa469c1511ce5233601280151d4923161e383c91df212b477e4677a0b243ca05ac3c3078a104405a8e211d96091400d851b04a609247c08f1d0cee4b047b746778a3642c425bc2f91f81101684683d2816b0f141e18411122a163c2b783c91e1612dc50688df142a50dc0fa8845111a101405a89891bfa27e41a0882a880b0f141e1841111be163c78589cb141a50dc42387751082205c86282d512f2483c1e183c91c423e447d992e7241600c42d086771f7e10ec7dd840510160f3a33bc537054e171c83f8882896f0f141e18411122a163c785856f096e19dc16a88c512da240c4bb4677878a24547cf8e2100a60f0c7c884110b1e3c2c2b788d30cee233446d94630bca07dca4d48d3939a283c2f290228cef12dc1e289151f3e388402983c31f2210442b788d3138e19dc19e93aa91a700c4a86853b263119de4e38977130a4eac1178333107e40aa25bc3c5122a3e7c710805307863e44208858f1e1615bc2f385fd10ea223425b88e126de234c29d8676896f15bc2f385fd10e243141e38fa907923ecc6b88d6d0a4a144c290851b23c24394507891912ba09dc4cd91d5140212dc83086450c9250ac4fa491987863e4415094a091a71914324942b11a524561e283c3082215bc49888c1126a243c49149118e261c2434f490f8e72240ea8885e522e523b625693428457156c11548eb811e1684a5e48bd899a135426788bc916b02943ebc5b91e61125e0fa929d09f5121e0fa917486270da444d42d7ab7a3b6c48a42d59362121c24b88b511d60e1c16a81fb05ae24641c592d712d625940b9837d12910b5e27088d113d213344f890af13c90b5646884cd05aa083c1c385250a26148428d894d12c2257406785e503ea45649d3884704ae461216ac1b9070e149427085130c82006c186851b048a090401282eb0a420ee41e183c5078e177447687d70c463bb47888efb1dee3b7c7878ef11c8a3ad44f4859905ae0b542b9803701160c4a476c4e106ae24fa475c525061a0094175801b0a3623b412088eb066e240c79b8f171d821034a414903921e))))) (q (q (q (ReplayFast.packedGroup 6 0x10fc21488e711e2246498082c90e2a031c0ec80e909921dd4423889122b1236e33b88c706761ce44b881f5089a082410588e711e251ac98082c90b72177c06385fb10f61ddc07588db22b523c64a588db0412456c479835712c5239e4b8820904164c04164870d03a20eda33bc5150a460a844b886770bba0cec39c81f5003e082410580131c920294062843d08520df498082c90e36177c38a80c7251e43bc8d380e90b861dc44d18a07286a262a46ec7390bca43849734677871619dc150801f0416004c4c84677918e0cec39c81f5093211344df84370b72033c2f2951b22e221ec3bb881d21a632a403783db08221f3c1c5835721460dfc478867711e9231e2268926917711341bd891d070e239a19dc2291192237419d88c30a2a148c10588c712aa08a4464833b1186231c370873912e2232c2f285b90bf621ec4248427067608241c586e9117655d446a91e72829231e11488c90676230c22688bf003e004c062843f0716238c1078ed10b86237219dc37b118e0e1c1c488bb0f0e238a114c73d03ee11344b8820904164c04164871b0bbe1c5406381d903be4a3c95587ef0fda1ddc43b88cf238e03ac052806f11fe27244998987067608a247fc209041617f4756856f0b723cc4712946b122d113647f81f7089a1ce44b8820904164c0416485df018e233c8e392ab1d5a02943f787ed0b7239243bb887728d6252c86992df0bf92466061946a9217029497348ff92e20824980871b123223fc46481f512160ccc042941f04da26f42b783f5105649d44d948ff91fe25c248cc20908161024136444d92e22374980870d089a474c4dc444d92e211344e448e78712239c3c3893a92170824a3f48ffa7d24c02226c0cf03ea0824105930105921c6c2ef871503b2077c947898704520ccca3f42298e7a0e6481288990f2a1fbc2668499103a113c22683db0826125426489f714061944095822891ef0834104820b26020b2438a9449133923be92f838e91c31cc4a7a48df819e4bba46dc3570f9d230626a922a917b3ccc804824b1dcd22860fb91749123278447f84d113b520d691288908fbf07cc4d247d5815639523dac5e5293d1b861058e488dbf3a2c76882f71ee91b6617b81968d1716e4a3546818e5a170c36c467785a6083419b820f1da90c56aaa8314804b061c01245258af2144a290c6e10dfa1b7a28dc2df06f10aae0ba86b706ce0aac3da87de8a2707dc27ac5e500350f26340868b0e4d0f1e2aa8533049615f21e2c53f0a623b3a10bc03b042d0f0e38d870d0d350b5601d80f7042f43a41e941a18b364de205ac1f103de07b453a4025841a082c3658378804307bc0f688c880371cec9d44015816a0f1433380150a4a009428980210a42146c15083c700360b544d8829b11b63b847ac8217054a3f4c1e1934b0bb9006e0d0884d0fe2006c05a93a4878f068442687f1003602d41e28357274a26c20d0c1a113ca006c00a81f127f10f0e05a83c50cce00542928025042e3ffc46f8fe08343146c1e1801b0b8602d41e381a1123246fa1e3c01b07861cb400a9511117a13d21e1c3c3016a0f1400a8a130f2a23821e1c0b5002a19dc1e188ef05aa1e5448543c38cee02d400a83c709be0e2c4d88795070a0f14292802505da44ec1e495770786006c48c897713ea28044cd898505aa194489946778a36006c05a8015078e19dc4d8873b0f2a0eb43f387d91216137c1c28a01256a266a33bc51b0542008429082b7053602d41e286670a4a00941ab883507160dfc9a588f704ee0b4c7aa41a18a360a840d0451b802a236c33b401b8faa006c460851b048224d445083c50952103400a94ce92030ab494648db89520f12460c3c506a202d400a84a91f0122861e28015120106864d882d5078e0f2446d91d511420df40d040b5816a1f561e284a90fa902d61e28015095202d4037892b118224c449a81f50e722344491492b802a0f1425480b51d9609542068fbc920312a405a48db8a4a144c290851b1336236c4bb895d141a376c8bc890b0716284a469c58f04e1234606789ec8bd7163c13944f9a906384a274c72f09f10f162f584e9078a0e144c945eb89d254e42f589dd120213444f248a186fe26c22f5c5eb13c91b6e01893188bd7234c274c9c10db627c41e483c7078a264c8ea89dd0d5613a44f5872b13ae00544f284cf0c46210442687f110aa17ac4ba895105a91b6e1cc839f1291188e39a84f4878b188c48089e50db656bc45089eb13ba133c1e2817312fd1b6e26684dd2b6a0f141e189eb11421cac356839b002a275c4f2897f138223443f788570bd625d436d82d4878b27ac450872b0d5a0e6c00a83c5079237f41e189d713ca27740ba89c111a21f843f788570bd625d416a9025068a0d9c199892b04ea490a468c84909e9228646889f08db70cf4812462391a227c40c595b913d61cac35688d106ba0054292802513ae188c17686db02e622844bf888d0cf60d0444d89b091a354e446849d793d60f141e489d691a327a446889dc93a3215435886b5211523464f28f0b13a223424ebc6490c9656aa4e8c6b709d20e6c4f580152a2221044eb864913a1275e00a9511108213a44f583c50792275c6fe897f0c96274642a85e51381273682e922293973d5c17c8f62938f3d0476082a51f0d26260fa8e1692a30d0481242d79e82) (ReplayFast.packedGroup 6 0x23644f38021004a07b411480cd00aa03a43b890c521ca08a44ad827713310156055895a804b01541c489e7136a08a406685e7004901564f38021137e284427681ed0452179c1cf820d04121cb44cc816f0d5a22e402a80a528d616e46f9951b242e21ec322918902460c44198898281af3a3473d82f91cd90096a7d844d260900860108025070627ba012c95b13ce008401281ed045202ac8ff8773217e27bc00f818b00260314106820b0db100960c58229003e082c00988e307060dfc06288c311921f5c8e1402193ce009411485e70042035c0669261129d035e396822911aa230c35584d30b86438c44e402193ce1cb4012835d0452179c1cf82a106f600843a788cb11aa232427680d702e21aac26991f317ae20642df87ef0fce1f9440e90c510aa45a48ec920b0aae182a3a7c025031622d41ae874f135d182e30587b28e9f08a4066872d0bce07fca7d930529ea16ec05380a90fde1f9c3c58777103a431408b87f321ca0afc02891010f621d541de8ca9116d0cee47a894d004a0dec48988f9116a48aa16cd0bf2a410676104820d27fe26cc19d849b06a226f208cd20f23b2482ca8f93432742205202ac16f03da13b411480cd073e07fc07487930ee21dcc86287d9102e42fc9058daf25da483c0ce819704f6015416c84d302321d3c40793428db3497c0b58e370db2392a48bc26d122d28568bc89989427179c00d4a0f92e20582506c5430c81282e68c869b141315042ee4a0780d2369a502c5890b0614a2501c739233928061a081f3003527fe0b8873d2b3127f605591c693f727240dd45b5814216d414d49f9a91249f24fbc37903d20b048aa49f583ea457a3d4c5430c361a4431f448f891e379c32d82ea8b030dcc1c9457f8e361c3434e422b8f5208aa27fc58109fe15fa4f9c02d00f127c62b2950493db0d046588886802b0054ac049eb802a56424f4c0152b05279600a95948baf00542eb49e1802a49ba076c01501d9222600a88888d87005436149dd802a54da4edc0152a75275e00a94fc9393005490d49c5802a543a4e0c0152a2526e600a951c93630054a7f49a5802a52ca4d1c0152909267600a8db2933700549254993802a47ba4c8c0152149262e00a9104930f0054918489f802a227a455c0151155261600a90d892ff005484e497d802a42ca4bbc01520c525d600a903e92e3005481e4953802a4102013c015004d14a600a85288a4349548f88520862b1fac3f387d30fb20c524a4c2091c4a3cdc4a4895302a239b24aecf7305f23f2a4a4c11512ba08344a48d4b0496258eaa88ebe92bb082479b822912a63a9c10e85270a2a18fc1a8897c92a7082479b8e2502a225744a9820d0496257e17b8f7292bb083410489559e2a3a9c17b8e7692a739b41258e88929b0e0c1c688f49293083410489491d6a0bdc7944949841a08241818ea892771a541c949378af2542a3cec1db0f3914960f983ae868b0d1429249358bce2532499c1f72a9124c6092951480db036c036490ba7ee242a47fc52711fd146e0bf851a92571cf4a3b49279a6233f2491c6bf2829248629d91fc923f0d24ab5491d83e65292329c6532a11246e39e94e4920302544804919802a0adc114913c921f07c476e490d866640d2485c5af210524161a093ca91ff197482948f7855a4f8a3d9c2050f6523ce1ce929a8acf159c8a344f989f23a9c760824d1c1523c610e82d31e291b86106820927fe254c4ad85270a2a148c28e849b0dc1171629b85c491b705d495148bfa556431c15f48bb8bce1ce490e90e4916b22ec26a88b4917724142678908916b134c4ff467786ca19dc1b346e1aa32509a33bc27d0c1908a611489710cee26d4505820d003e0824105801326020b2438d871503b24a3c1bc898313321b8421f88b512b603141c58a110b8649b245ac22912e24c0438a820b04120b240ec8677136a1b84214843d099227fc106837913321c6c947898307120e1c508890909a60b4c7b846e184520834105820912e20b240ec93010e2a0de44cc871b251e260c45a895b0dc20b4c72548b584520834105820912e20b240ec93010e2a0de44cc871b251e260c33b89b5141627141c4838728d6284448485b90e5a0b4ca8d946f25d91b8611488d90cee26d428a852304160a8472480ab0bba1a2e1c589088cef25c411489c5041619dc98088d90bbe282c0f99557116a3ab233bc229138a256c46c81f314161794aab8ead089b02943454229889a19dc45f81f504521b84a4b891e8cef08a445d867711b615bca4c8229119226a448789b891b708247128229117619dc104806f08163abc3ca88c9135207d44688739137119de1048677081610341ab8eaf1e5919de33b84091c423b2c10482491e3922ee22687cf117608a4106820911b6247c49b879506660cf4898891a91b7082446d8e2491cf15e42fe48db917608a4104806f08163abc3ca88c9135226f40fa8c2d11a122ee114844d04121f3c37086770816533a370c44d1176245c114844d124222fc49985e503ea544439c917b108e16e43ba890b0dc10cee1068209226108a6114833b135d231e09992268cef0824712433b889a0cec499867712e2257c106930111ee1c6c9478987041e22461698ebe8cef25c447b8387121a0e243c38a16867725c419d81f5089a08241058739118e19dc46d80a5087a)) (q (ReplayFast.packedGroup 6 0x4e7408a84f118861ecc6d5876908f233d23d9c4f1227e086c9ce8115183e191c3d98dcf19de12b403b8dcd04c64f1421184271692141c6a38dbd1baa08449e947b389e2310c61b8479199201dc2b78a832756314a3bccd9508f236423a8c1e30e3a0cc416890a10fba1f2c3a8951918a9191e08a821b0632191c02b80771966334417c8cbc8c8f055468b86470ed71a4431e476983ce078c0ea81dd198236b420480768ecf30dc0f1871d06660cd419f8bdd16920cb4197930305a2086c5e390a124a236ba3a7cba1099e2e620e1c651066a0b4c0e183ae8dc3364c0d982f719cd1b6642988608d5f34442568d148c8f191c6f8468b9a2e1dac66a46779bba12b46f2429789e213bc9ce93b929da0a5a327c1d503ba06ec65d811500ed191e17c8d968c1b37ac1818d1488ab03ec22a8cf28c1717942dfc1f71d5903ee07d8d2a8a0b014402985048ab30d4432c95190d46158c8d8823f02ca40b484245578b9e17544dc448f813a055c9f24137891e04dc24845238a861a446cc44d78cda0f3425dc7fb0fee21bc3a688b0804b1fb443b872d0bce54c498580250bf91166055929e889b38ec73182f91cb9105635f93dc86231d9c999422b9f123b0417c8f6483ff07d4074419d8e7217f202ace0b2512386a010c2f91e7d007e34a8420800308a44f385e70042015446780cd02320004a7d9305255622fc3f787e70fda1ddc86288770fe6439449a802b00a2166c153801e823307d406687390bce207c40b92090f821de443890e5057e03ac074930b0bfa0144015859b003f14b412885cb10d61d8c03c400193ce0154467819d004207d4114873909ce179c8c38ca9003e11340009175293612cc25a8310800308a426b8415082e0efc06681ff000245644fa8cf10a12210401580530a5a154c41985cb2116218c357808d08b212ea000c22909ae07d426884b3096a000497381190eea211c9fc4001877e07d411480cd0e72139c2f3839f000247849fc88d10a5a21048fc802b00a643143ec885519ba19dc15f400187b61ce427382290bce0e7c1068209093200042fe906110f621c4322847f23124314091822b057d00062b7852d0aa62524832886310d621943a4876d0e9a4ccc2be800109360f8a26bc41703ea033439c85e721ca477c3df90c510921ddc438957501d64c2c2fe802b0a5a3402226c4ab0042233c0fa89e70e72139c11485270046082c4c4921309f612cc25a84ad02320c4415482a708e63ae2188c49907b608a42f3839f041a08246f985fb242e21ec322847f2312048c115c311066212544c0411983ea08a4066873909ce179c1cf92e711ba1e4c3b8856f0902431442a8949057e0c44115401f919e279c02a819d230e00840fa82290e72179c08c87bf10f6439498585fd0a5a007c9a1833b1022484c41e84d709f5007e11480cd0bce1efc15f8ca900b243948c3808f0e7221ec98585fd0a5a0efc00f833b9a1e41349a1401f831608a42f3873910f617f4296856f0b361efc15f84e7073e083400f81ff00260a8415382a5018a1d5c71c89490c22183442b419d8452273c4d4838907160dfc4a588fb1bb6263a08cc1f5045203343bb80e90232273c4d483890716252c05588fa823307d4066877701d203ac39c884909f65444273839f230e32a404581190902072c0c784d71072200420d93431175046606685e7023221c486290e5057e4d0c82b909a8233179c98585fd0836415c9934055919e279c01087390452179c06681f500aa155c2fd949b24064aec43d88710eee207486280eb0056046419d82451292274c3e74119845226a40ce811912f50cee01081f513ce1ce411480550aae480c06685e70bf621ec3bb80eb005621c4862881d014a45d426a92bb29361b3c28a852304160cec2ee8e4904521134370811912810cee0fa87390452155c90180cd0bce17ec43d877701d600ac43890c5103a45d426a92bb293637cc27382a1070e0cec22693091952046423f822a8aaf155c2e185b90452135467880a5019a27d403785e7274e15bc0fa8739211e47e4104946b122d155e2e182290bce033439c844d0aae468411480cd0bce07d42ab87bf057e43942dd85bf0b861ce427382090ade182c40f877901d603a4037825100a2156413688b28c1708a406685e70aae1efc15f90e50b7616fc2e1873909ce0e7c0ff918719520efc04780590c1609442ac92e719e21dc426786d310aa1d5c327864d0455182e11487bf21ca461c04783bf019a179c15f85550ade16ec2df873909ce0e7c0ff89f5099e1b4c4a493430eae215c406864710b515663f08229073e07fc015825119ba4ccc356876710ae023433b45578b76170c0fa88490eee207497480eb01d200ac8c3808b20e1113647d89a9070e252a012c5bf0b86179c0fa80cd0e72139c1cf87ef0fce21243bb90c52a2213ec07580e921ca0afc369802b04a202242aa802510a9015611489e70bce0084066873909ce0e7ca9894fb260a48aca4c92ab117e170c2df86d30fde1f9c3f688550eee431443b85590fe6439449a802b04a20224012c66b0ed1008611489e70bce23640668025004226d450894fb260a16e42e180a528d6256a010c0250042279c1148a1112120e1c1be8a1512b50096010868b11b2279c0108229019a179c10589b5121253ec982838d0b720294724895a8043) (q (ReplayFast.packedGroup 6 0x100402383fd036a152c9cd812903c613c40ea84ef02ce048400e842d08a218fc28f84210cee11ec26ccadb096b2b5c24d8ade88f70ff40da939b085a13bc094804703c607540b38121003a152c228863f0a3e108433b84d102e231541ff81b50666045409484ef1afe015c03b8673086651845a48353299911460da81290d220d646bf805708662a9c2688b488867086c66f8251191110b609481b507fa078c0ea8167066604542778c4b15b207c41b3869100ee10e4228436789de13c46208c4b0c564bec627434b954e2d242688b4685574dac80741b58e1e1c5c26681c10df6109c0da41c1825207049e441b58b7204a427781c1279206d41558adb15a22b6456e84b3096a17942df94cd06fe2b041cd8ad10bca2b6c39c84f115ae078c272871d0bf6485c43886490ca21f6456f8abd06ca0d2c92442ab825216e427782ab09a207c461a8c4d0bca3ab4a66873909de13c4620836710f6212427e849b13a6313a1b3c4ef186a179439c85fa855716e42778c371896314c25984b50bca0aac8e08c1e85572a0c09481c127920dfc5fd85db1736314c2778c4b0b721c840f380ab24d20aac2ff8bc6836b04a40e081b52791070609484ef03824e3c56d41c189de31aa0dac1291bc6070466385db036a2b6c5cd829781562a0a0e0cd1106060be467394671b2506d62dc84ef0382134461a8c4d036a2a020e0c5b902522b745688a27036b179439c9187216a17ea094c129036a07046f1868b060634420e0c4cd03ba07540e08429037506d626681dd03aa07040dd8129036a10cc37a8d191a22187437041b5899a07740ea81c103764e6c094868b017e02940da8297085a1d9c23d87b306ce10a46404367814a1d9c15283672ab6309404b88f71a910d9e1c2838b17e229cc60986b702ea0d9ca0192e688f713340ee81d5038206ec09484291a2110b6094868b099a07740ea81c1037602940c584ef150630dc6258c5709b20e141c5883d17f6307c43486b702ea555c23d8d111a3e025c21685930b8a342a14bc4cd03ba07540e081bb025206d415086cf2ab6025c6888de1054a35249c686e082531a2c26681dd03aa07040dd80bf014a13bc09487d7052e1f0461a8a810ece033c367872f2ab6471c21c843f183a342c68f88f7007614dc1e988eb19f10a5e09482970fae04a420984cd03ba07540e081bb014a348c35787670dae10fc68f47d782521a2c2778c4b095a1f0414b860c8f8304a4209939b0d5d182e027884a825313340ee81d5038206ec05284ef0252182c3b38c4a8c1704a434584cd03ba07540e081bb014a06d427884ad096612d423d87b30f820e2c5448c4906060bf410781f525f62d3c96b860a8f8313c460d8c1314e60c0c17e82f7041e07d406788f316664bec5e98c23069e36e49cd8daa8f670bf417b90250fde1f9c3bb87d921421ecc9738a89070a29923d9cc3d070a2fda23dca8318ae0bf417b838507162fec60f836503e64abc1d541298d1600e410083bf099a07740ea81c1037602fc05c81b5031613c427284ef0f662a0c61b8c4b18860bf410784ad082e12d45a487c1183e11ec094812719a6046a3e0c4f1188613bc625837d17f64b845ee834711fe446c6d547b38d9e1a2c26681dd03aa07040dd80a5036a13bc267872f23da30d4540830305fa083c06781f525f62d1c30591c725ae30723b3c4ef186a2a0462880cf071630743a8c73d238d1a2e0e08cda8c1713bc305415f83c60754207815e8c9f01fc01346478c02181c304911b1b29182e62a8c4f099e31720e0c1b30382191a228d39d199213c42778c4107fa332c23c83eb198907060da81b30382182c22891ed273a10241fa8d731ad611e46b1460b899a39249e283ff088911461c581b503824e740d984ef0b72114461a8c1d0c163132228cd6b19fe32ec25682a313aa359a0e0c45118ae193c60f81b30c8e07042788c430d1635cc541947b18aa33fc6ad868f05fe361a345c1551ae507060e08c1f0c9f0df45fd84f1188613bc625870f03aa0edc19992e106922f72323c4cd0c9d07062778c4b273a114462b86ab09e2310c61b87310382314a23dc399019e23840f98da283830e6427285e5038111462788c4309de312c61b939d022a06d4272838507162fec60f839b0d6e314c3dc85e50e762f1c9388bdd0c8e07066b584ad08f211ec42a87070fce206c5eb81c108a1191e38e93031692083c19f868a836b133438784f103aa077438e84ef036a312c5cc8c4101860e041c3838d03762fe460e8c5103ee4c1c5ed81c3189e0d4489d93c1262d070e0fb849b0c9227b20dac4cd03c61c3c27881d503ba1c743a88767036a2e8462480c307020e1c0dd8c01184a1adc0fb873d03862f8c323833306820cb462e93c10d3e1264a4c4647984a13c4624873d0d6e07dc0e18be303c61c7481287e70fb24284168832d066244ec3238769893631720dac7510ece13340ea81dd071a0e2c5c98b850e7a06d40dd80a5149a033c8e341b5871a0e2c5c284f1172e1d443b3873d070a2dec35b81f703862dcc0f1871d022a06d419682d1256242820dac4f1172e1cf435b81f703862dcc19990250fd61f9c44687d921420d445cf849b036a0be4345476797360e3462b47518316133427881d503ba1b3c2678b9b1886030c1c0838703762fec60f81150ece4b845ee87510436) (ReplayFast.packedGroup 6 0x1340ee8d030b8a363c9da807a8253025c6bb81b7022a077402384410242041465e8d9107de01da07dc0971aee078c0ea805702c201841a58129086a03ea094c0971aee06dc08a834b03ba057c27884ef1a2a0c1423c87cd1882310c4818ad681f70f6c20880971aee078c0ea8161036e045407d83db09de025c6bb84e30d9e01340ee84f11b4217146c787790c8e14f4a6e8c4118862b5c3fd817110de566439a863481f713bc04b8d7703c607540b081b709c61b3c45185ff020a4cac090800d0cee03ec09482a9190a32d49da8cc2825332ac6e393b51a7103ee02680fb1956371c2168d3881f7375c09480fb190a10b466141299a76322c6998d2d00a6537423c93c70fea140c9b640fb81f632746e0868b101211f207dcd130b7e1fd4124874909c9018602b85ff03ba025c6bb8d971a2e018467581b7020a228c99581211bde332c0068047055201dc33b845480af17fc0a88cdb081a0214026870f0e3a1a6c02b847b00c301346f883031a2d015e02680fb0bfe1c940f382450382349c02f8550809b17fc04b8d772736362437b878f07aa121427985231afe015c0268d151a2e342c01d853107a61fd43ff87f70e921d943a6847d1a1a10cc030850d025110ce2198c890a0a27ca279c1dd07aa340a242c3d5012e35dc37b81dd0a96190430e8d0287ab0f5427980971aee1bdc24285ff1b1207742a586410c3a1d9c6cb43d58ebe1e3c6bf805709e6092c1ea45bf85524a5a279c4f31abe17fc04b8d771b121d7c6bf8057049614cc02686f7090a4e6c0ee90eb0a960fc433386410afa187442c8d951b2e16fc3a4847c89e7025c6bb85ff1b1235cc3af80571afe092c29987b30f1e00e404b8d770dee4e6c1e992970fea1ffc3fb87490f461d341e386670f82522c6cc850d00c213cc1548cc908fa33123e0c75f00ae35fc12587b303ba32f464982a31b3a35041eec54707b91ece04b8d770dee13bc0dc84e28f1f025c6bb848519b504a66cc866702511d9e24c878e8ebf150c2ff869103ba4aa46ab472180be19da345c02f00a2092403c467784c64e021a5c45327364e741a545ff82be356a283c01d053907760ee82f719fd0f566bf8c911abe014429894df0ebe27ca0eeccdb19fe0be404b8d77090a361a0afc3d503ba057c6bf824f00ad057e199850702be17fc24c833303c607540b185078ece07763d9867703ba010408280971d4a35da0eec7b30cee04141ea8343012e35dc28381b7012e35dc27784e302421b3c014804703b9141e17f8253195d07766918d0b03ba45121eac0971aee0f543e087b30cee04143458507036e1c840a98121191200a4023805325ea342a390c7c10f661a2c69183d50a0e4e7468a833303c61c3c27881d50e3a1c8434f84790ce24c7c5a9468b8f821ecc33b810505fe025c6bb81b711464cac0908df519a2011c15492971b9519de33b868b1b411f061ea833300ae1f043b3815e8f830ccc0f181d50ece058a1eac3d506661c740f1821b065e025c6bb87b30dee13bc2718cdb031606e417e82f31966340c019861d0c823464174854b1a3e0da468593d519f11ece3d98d23060233523d9c2fd05fe33ca1eac3330e3a078c10d832f0406025c6bb870f09de4e743b386770f661f0434e83f908060f5417f8deb1b4237646e583c1020a49e42ad853f036e228c175836909c637d43008d510d9e166c152908a87ab1d9c33b80971aee340c685810524f24cac1ae8369114632cc67c83d51a3d1f0604b8d770f660ccc38e81e304360cbc3b3867709de054c3e08d03020a49e49958369036e228c6598cf909c6347c1c1837f054e4d323e0c3330e3a078c10d832f012e35dc17f8da1195e041493c8051005e228c995835d06d201e46fa8cd11aa21d7482c92c68f671d9c39083330ece19dc9ce87b30f823454691867103c607540b383fb1a1a11f440291028f830ccc04b8d7703c6075417f8da1020a06dc090804102cd1ece3b38677012e35dc08a80770f660bfc668943f1b411ece08a8077012e35dc659943f1a051d9e04b84851aed1c866f882ff1a2d1c5e35282408dc30a9468746af89e219ca345c2ff1a0519de17a82f11a4519ce2b083e88c1b11e423e935126390a3e15a828f072517fe68b82fd19d5171665782f9192916fe67282f71b2104a6094857c89e737a423e8dd489cb32946458ca308fb11e484d44559b8634d4652842d84924a5a1eec5ab0dea11f21a5c4ef09e211549cb860d19d1071e20d8009038d0776300860709e634520daca311452133c515409783ba025c0da805707ba47a41a543dd886635fa0eec1b5012e015c6bf812909c907066bf8129849633fa04bc097036a04a438781d509de0edca6681dd0d1e07041a08d5a86cf161c29441dd812e16fc1a581e303aa4c7a0e0c12907b9025e2df834b036a150c216872103ce1a4413182cf0c7e147c0e081dd0812025a0eec4cd278a17141568444812f16fc199834b036a150c34892a90c7e147c0e084ef02520d4ca668d730e2e10b49cd84f103ba0de41c782a1056a29fc04b81f306ce1abc94b8dc1095a36fa2e2c4cd278a335c22241c1836a1bd40e045bf848a06d42a185bf02521c3c0ea84ef076e533419f8d5a8b7f1a4431f81b50a3242c2216c1e307fa0754216840102c11396042834b825213bc1a5447b89e211465a28b4c885b)))) (q (q (ReplayFast.packedGroup 6 0x354628691489a0334044d24d4f92e2009c0f181629a9716cc14c4d49997236041548cfc87733ffc1dc8ee09a8f52ac7cb4d418abe199269fc2a123ea34ee69e92b9197134e6298852d1f2d34d601d8e6c9a6714e470844838e1e120a698ca07065934be50391cc9a5b077c2e482ce9a5702749aa4d2986d20ba428f8ca69a4f281c1984d2383fa0e8485190f119e5347e67982689a37027414e48e391c6553a68bc45110453456747846921a1344684f8cca8d931b243628a049a1b271485548e391c6447a685c5032161340e59586ad16bd34060218164930b158c434898499ff1ccc33e4cf98e6a1cac6384cf58a7614fca588f10968b0de43628b4499e7158c3234cef82e22fca623c2c304d12b8e62384d5099e2b8a675c71b0e1a1a7a674c6c50d922222673cc7907a933962b0952a99bf1b141bc4cd18e26334266ec9b90d35336e26a947899ab1bd42a38cd38f9a1772660c5b3198133462db8a069177042445d4ccb8d964f5a664c7cd0d99331e2aa85531e5520463a18810998b17542e78a06998720241f44cc186e20a621aac35504e532f60ad81550375301e732866f1ccd2f9e6378c0717cd32ee1a98272996b007406e4cb38d5e18fc2868664996321a411d4caf8e260db41984cab8882191a652c431225528663758a1899474d140e88ca288db4fec2364ca3a81a145c3234c9f940e077264ec3a7059640bc0318c6a992b018c1204c91894a54fa645c3a703ba198c518483d876620f2644c4010889321639f85c4990304c4160833098d711041204137a13e04da627d3eb0821169e2d386c50a51197e908865f0a5130ae3258c0186724e2a5fbc51f053929765448a8714ba05cc5324be39502133c544457f93d215fa5a9d1c506f22d163648528956f07f42a84a31874e20148664a29956e407250dc6c32871286637981dc8d0b06e43424a1787fa111250ac1f90375284662a8c5d09aa2b7a503c6610cba14a24fbc2b704520e9c148836f12e207524f8c6e703b927be36189ed93b613224f3c73f056e08a4341875f13d12756357863e939f153429449bf8d061a340ee47d783f21f5a4b1c2b704520b041488962937b55e416549b5822624624d9c1dd06f213cc33249b186de0e3a4d7c2b704520e9c37885cf0baa187c29449a98dd21bc40ee499d813203724ccc9b90d3926460a1814f03a9250e2b58942931f25dc2ee498789aa2b724c2c241139225d40ea49838e261c2434e49818062353a278c2632259001ea6f87ff0eca27cc003821683570254926809508aa06ac03384f092f707e441248a9a9ba19b445487f692ef26e41ea496392e21eca25dc66d097653724adc157028a1c3a4a7c157028a07524a6c34d268d123e04c848e82b31e344ce4147828e05640ea494b939207524a4c105004d235646a89629283152ca994917922e390c2968e40922f14cc29c8e6a92271cfc484c97d0df5240e2f2918091ff0bf41808ed291f71b0c2d848f992e2421a47bc51f05d123d676990311f9923ae4ed84c691c71ba428148d986de0ad246ac3032add23467a28fa4919f3b347a682a51f89232e5d58f869193181c23c845c917f0a8472488bf2219230e1de83c11f39027e04f809b0a45071e7cf8f1d0ab6071a45fd2f1278522ee27982ea9173180417545b18b62108245bc6c30991214635f8188901f3b2c74282f71edd071e7df8fb31f523c747dd81c71f811d4e7698ec71da23a9c7668ec9038f080c0e3450ba132467c9cb41c78a6a16641df84ad0c0e2144285880f0ea6071a45ac41f098922ce75e8e3f054e3c22458c18302fe009a454c74d09fd228e0e891dc913b0e9409881d48ab30d4432c84a90e7e563434f85830b12163c4f483d50bda1562435c369213121a6033806303a92196088862723c9218e297904690b715440d181d490a71254a839200907b0e84190831f0f4620e604e81d4903f1ab4939481b9da63f2c12b8e2890330d640b24815858630aa408c65709461a8a406c3f708161252026c04d13ed20260268a06900b01344f8448f809a123a1e4c04d07911f9602695288fbb0134a0c47d7809a56723e6c04d28951f0602695a08f67013495f47a3809a562200ac04d00291e3e02691508b9b01342e64779809a4d6a3b3c04d28a51d7e0269544821701340854727809a549a392c04d1a351c7602689b08e1f0134a2f461f809a187a357c04d2a45191e02690268bff0134a7445c5809a54ba2a8c04d1bd9148e02690768a0b01346944503809a377a279c04d241913c6026899089df01344c344e5809a4502242c04d20f111ee026906a88ab013482a4441809a4462219c04d115110b602690d487ab01344c24363809a41b21a5c04d20d107a6026897683cf013483341e3809a416a0eec04d0e4d075602681e88383362ca5f415f83f237140b141298dea0e5a07dc04d04121b8c37685cf223214a204bc05f04ca46aa03dc55b109d01de288859080c303dc1b140578a3218fa026c5ff00ae055467f804d0606336a026c04d1b0d015e04b8d7703c6075402b8161036e0454030834b009a17fc27784e30d9e03ec094807b020a4cac090800d038207740af8d0d00ee32ca0eecdd900ee33420afc15f0c0e328c9da8d3e8383330c6de80778d5e01da0afc53d1a261fec43786350cda35fc3578677193e4ed4697407b80ae) (ReplayFast.packedGroup 6 0x3e02471cfdd23ea238a7eecfd302ca15bc79481ab08aa09348168fa91fba24165818b0715f22bfc54e849b0c9224127eec45125993ea61fa8de6849b3f4c0d58fa9226e16442a2824d160e2be457a833d132d3ea67e9856f035609345818b0715f22bd457f8a3303e63ea222ac20b0086025499d897108a93f4e0d581fd217a0edc3a0807708a2455ca574fa9867a20aa795cb0706722bd258ecb1d06722d72794c1d122cd06ae0e08f2b09f2158cab8816703f206ac00c800d02420592126cb17119506ae27c85632ae2059c0fc824d04123ea4a9291ab035644ec2c48fd31e5233aa7e9c6590ac608241ea8396835713e48d595250ac655c40b381d102ca437c0d5902f0e36473484a8e491fb906ae27c85630b22150c7d490df2a4a55c40b381d102ca06ac7e98fdd87ea379c6434fd3919623d4338833f18453ece1a1833716ed3ea60e081fd02ce04bc851952509f13cae7958f80980f407c1548c069ec7158cab24f61835a21a27acd037082125b64b6849e9eaf389c70582a91bf501d601880749eab14c429b90089e97173c2944f47a33e51d27a2c5430b213d0e50285af0b660d8a79ec10905dd3cce7c690fe9e634f9c24a4f2daa3642d46544f2b9c42094c7654f298c3a262a33fc6890cfe0f543578a0c9e3f0694434477d89a62a2a340cccd0e061a0209dc77d04764f3411e813b2a553c762f3949a9e230bd475f4f0b82120bb2637c2eb213e55f2616d4a5075e30b46374f09a5f62e1a783c77721a53bc69788ef09cb3147c72c4f05970a22645cd4f038a82160c4c74ab98bce179455c4e9786360dac0ea41b18e721cb462b41a9836206a40ea49db93b6132a6abcd571e45238e42f854111c61bc42ee4b538212035a0bfc17f16a51c467628ea71d2e3afa34dc71f0e221a6a77fc1af034e07526e7cb330f2a2d22668c71b19a104260848dce9dfb1c7c38886a29d3b151c3e686e30bb9225e29988968dcb3a7415a45b18dca1afc2d884449df71b9c3204ea99d023aa47d34d63a8ca1874086c10d0212358c1744ef988ee444a77bce7d1f120bec7b24ef59d8a3b241ef8ebe845b15541164ef386d23922778cdd107253bae39d88de9d1f151c747469d8e7e1a72770c5db056a0e0c9ac4edf85fa0bcc75f4edd80ee48ba76dd2971bc93b6647f8dee9daf1e343574ed58b363ada171c2e306613af618c80d69cc70a847314ebb8b6216b42e24eb99c8e3abe01d80371c6923fe47f8e6d05fe3a32754c3031d893a961e3853326e1361e6c38ece9d471d7c9c3847a9d431b9c7354e9f8b8a31aa74ec287072512de76584b71edd3a6e7638f6b05f23ec274cd48105d93a5e3068ec89d2b16cc2d789be9d2752049df4e91849639dc17b8f149d1f556c2ee4d879b0e3a22393c3a50cb21f3206bc8d501ad1bfe37f872693331cfc4cc4c9f874a327a721c03d1c8539ce33091b09cd71c4c384869a9ccf535c7684e6595fa15e45cf4e638b6a392203bc51900ed2d6626a8b589b4f1cfc6d34e5f9a7e26a272ecf1f1f86092c7664e598a22177271dce3b1f292436486949d1f0a19b47c44e479c9e00cc73f4e43806e38da720d299133538ee78c824b1d85257e744895f1d9d385e4108d1c9c2721e482893429a534ccc059808b1e8d348e04b8d2283574d140d54559874a156207dc5d501f527ae00089ea8e3b07e438e4685855a1a1245dc2ad1a5107860f088ba99470b046514e118ada4332370c5390dc1278698089e0938327144e04da1806e4f52455c0011155320e6418d588c4b18946d04cf98e6633e245ac1f1219106160c288b480db04bc0364441843611026fac4eb24b51e8e1d087a2811b081404648a18bca22826f9c73322ed0f961f28de6827b198c09e4cf783ee33da6f8c1f92a0117fe2d285fe9bdf39f476083031f110a8e7368e79054638d210ec21d1a9937b658b89c69bd73b0c7cb82a91c9d37a67368e8b055238d26f2ce7f1d860bdc7b34de39d8239f417b8f649bc33e6476183031cfd377e196943112e934c669882090651377615a9481053d376e88a84ca862b0b4c0b783149bb3187c2494dd587060a7a6e7c10d03a9320e10c824719f9060e00e81831905373609992750e3e1c9a1b9c3730f39372e58e8b5f16ba05cc595419fa442067a6e4c72b0c6219e26e3c3c306b5370e4a984929b83027414f4dbf9c463c7c1248ecc88d3008c2344dbd86822c1a6dcc33515e936ce4638133094e0fec0b34dad8cae563232fc65f03b9235608a88d49b574fd41734da79372337437181dc9b470d0c19f8b8e9b430db4174446396e62e142318b6a9b3b21a411f4d979cda092c73b4cc982fa33226c8cb75043a2db2682c6af245d33260ed879d02f6332264bd0c51b5d321e5cf8d91173523be4778396849b086464b824d048e321a2e3c5371e6a171a64bc219192e09246824d95a5e211c46654d93843608f4220c2190881364624d8b969b1f276c2624d8ba5ba2a9a6c4c1d7014625d213bc2771e7d361e1818fca9b031cbc8b24d7f85d640e26bbc69d02ba31da0e0c1c125a51c9e393952b0a5135ce1238f3c88d711ac34a4d719ef23df47c18f651efe18ec7604d6d9cb63b4c1518f529ad7391c71b4d679d863e6417c8f669ac70e8c0ea416982d2387a6afce4f1d860a8c7a14d5b80861542034c06902660fa26abd1af1d4d)) (q (ReplayFast.packedGroup 6 0x46d487a85b906660d4444e81f90726169c712852098cf07e46f8842f20c5169e1ad831906f21c548178c6684730b2c45582c90e361c5448c810523ed08ce11c834d04da41b411c826d043608642ed800106b2050411982310e3a00041c985d90b4e27942e9874521fe10ec81084652422177c31e85b91d57286c8268fc6943740f4a668c01151653ec56e4239829a16e4199823906a2286c30f8e2516922d2c59981f71d553c7e5a78b49147a2ccca988aa68c3f086c11d82190c3d286e20890370bb20b2c45582c90e1a1c54a128a3084730a841ad82390bb2174c6338e2529460f94228461f9e3e421211cc35b0bb61d14000843b0bb2174c208823905960b241f28715146108e62ec835b0ba6281c31e93130e8a05042dc8333063208e411b87c7227e279438e8a1b0c3e177c8298521969e362c5a68b33154e18c42905053987e40f46008a8b20a541c648c902ea0db4d1c208506b9d9a4a5c7c94c67a79a104261fcecd1f86095c711479da1f21c7c81042e391560b240ef82e312310dde18d831d06ee1e740ea48358e6615e441a8678984f13148734a8b89aa134c6338c27187e1f7c54550698476417c35250678092418a55ccab92935018603087f4a0af33e4397873918e93ac682b81dc8f9b1f3475881dca0c7268c0b0505da5660d6a82dcb33167e28f49d58b4aa0af11042f84eab9d56179c2f28bbea0ab29cca638a84a0a72b7456381f31d554146281911e86ef07541bb8f0aa09b40f431890419846316454387df187540fe56e8ac7144e1f7c568497592ea0cc281ecc2518b630f43ef8a88a06b1f943c682e8a0571da426a84b4a027404ca524d8b9b162d22813d57720e60d6a810c13309261c2c81050238936306a262c17d09894086389871b0cbd407e352823aa03b2c7c175812d02c1078658f81e102c140660fa91f8821f043c8105013a2fa17e2775cac715ba289c7758ad0a013176c31e4c498e261c6c38f865e821b043417548a19846315462c88a118751ede56f8add157a2aec51387b7154d1da6624876918ad36f65ee8c4317f64b846254da39b4636f2800c993222d214611e84410d8221427ffc50d0a2e14649ec8d2e90a3086c10c823d047632c422080170032214214bc29715b5132e36184ca9fe706dc8954be19fe60d0419a8be09ff700c402893189fe72f4c19c8c229fe346cc58b445983ea11626dad0931b6a14a27f3cf871ef23b042df8e4c9fc702644c84dbd9b7a2be27f0cb8b175a0cf45ba4fdf9e364c627eec80903aa02640134fd392e2445a41cc09910713ece008930e9e573ecc7954fa9817e02e44b84f3382863cc6387924c8e4b04143924f039ef23b044e392969bb31b9c1e44d898b6a1112672ce8b1cf20a9c71a4c698b363512603c1df1b1130065f18a8296c31b041c74829969e2ccc5a4882914792cee57c949916052a762698c689427339429489dd1bb1238e21c82b48773379c79841d396ba0d0459b41ab88823672094c3b903a604a435085471dde32b40d580010b9e369a0d5c3b903a604a474786a0825306ac57e83b902521bd40e981ab0dff24345a6419f8266197c37f871b2a86536a094ca13195a3ca40d590f111c6284c1dc81d30356059408a819f025224320cfcb5d155a290459d8b63015613540cf92aa9427274c509838b0c7a06ac85e8451295d284e0fe8a130e820eda509c1fd02ce04bc85e83b903a632b479481651e661156023855087733ca40d58165142640b422a8a13071605947948cad21e225ec0e981ab0366274c31e845115fa0ee45a64a139426274c0b281d321f63bbc79481ab072e321422acafd08aa28a658c83351665284e0d58afd145205940e98f29035604548788455162e22740f58a1316ba2cec5568a410e7a4aac4fe80ab0fde0714a4a4a13953a284c940867525992a764118675295911564658455138d28a60e981ab214642f40fe83b70e8228a45818b07160a2a7457a8aff16c228ca514ca290c7a24325b0c49b2a2221143e98b6116120dfc57b833928a92d8632581f1180128a65ae8aad16c229048eb8b6287730ee46038a289bdb27dc1ca4afb80d21042509cf2908aa0592482c1fd1349238e816897b0499074e47181d302ca32b448289d30002284c57d81f9023e059c68bc42713452bee000812919d63c0c2e78396942715042d584af13721cfc34f8e9d0a0627a2482c43f11c7074c4e988e30ade06ac4828e4916062c145198afb15f21ce40fa85e5292617f2482c001120a07e405c8d00920b06ac0e989d3014a238c2b78d171426386421c8d4700620fd446892f326c9238e1ff88e303f2082c0b2811f134a02847948455036e1112471c1d30b120594794845503a6238c0d5856f13a6345c1058583120a028488693c311f628f421292f11a8642ac5a58afd154e475c5a749058ade0ffc68b8afd088a13344824d1796b62aac59b890392062d0233fc20b0cfd241651e8b4b239e2a9a471c1d307ea231a0e9c1ab1fa6074c86f911f226e157c8d9824d88a22c5c7c041d391c63f4c0b2856f0356074c816824d1c923ea4482424d8ade02941268d171606284e5828a3311ba2bea126d09520f5074e7e988e30ade3ca40d5824d1fba42ec0f581d303f2035416682c91bda2c1c57c8af5160a2bcc19e8a129fbb37b45818b0715f22bd457f833d0936) (q (ReplayFast.packedGroup 6 0x2bc42678ae498db40dc712432d940e0cb25ffcbcb17fe31748bc8c58980f3e3472c89ea953b2a7426a84d118d914beaac8cc2865b301c19644d78a5e135a755cb3f154e28f45a58b4d019e179439991709cef308c3ca8c54998743d420892f9198538c66138f249c570b14a064e23869a53ba6e6c98b205d193e041864e98931c2c6244dbf838244b427c4dbd83ea505a19ecabd15be0cf45634afb95f6059a6b4c40b081209ca084c10905cd35863e992669a533d1c84c4d118606382a44acf4d112a3eaa545d03f151640f24d9c647058e26ca657d28b0375309e73b83031d4d286e30386091ed927be1f583fd1bcd06f60de8fc2936b4e640be8d288f9f0b0411d4769a38a0e4a391c43704c11a6e76782f91ee506f67118ecd037a3e8233dc2191ac211f46b4426180c21034130423384660d6a2f7c3a50d360d6a2c0d1e50a324b02265c1ad06db0694272426184c20db41ab900886db0db438682610e460184265815106920dec81a80d689970db4130871b00c21f3c2ed83330bde26d40ae807f06ae51441a482af04820b240ec837b070e1c542dc843b084e132452e8581299e132c3b48f391b7a18c425a878717fd16065a4845120ae19ea130c36d0bb61604130878d1a310986030836d0b02098438a85df0e3600043e785db0b7210ec4da815102ae01fc0419451087e109c4fd878d27f63c7c50d8f391d9a0c0c74349b5810a0182130c261298516062ec836d00c200042ed85ef1316054403f80850106160430d861d13de090415789b493df0d4431e458186da176403080011316055c03f80850f9e1c6ca2885ef02ba10ec041842713de16041e182af05c60d6a314c001004e123c84345818bde1c5438d82c7258218a21b6c06102ba0db202cc0591d890db603080010bb610ec21f8c2706da40243468683028a055c03f808306ae27ec2c086af1a3116060f2858086db309c2ed836d0742274c1a485ff06f625e63f280d686db309c0308001087e01fc21d808302ae27ec04285d9084e174c2ed806f0b720ccc1b686670726467c81e85a71d723baca658de10d5646b44bc436d8002176c3a2835b193e0e4c1b680d6984f05440304b45863a0db40ee4a139f2a4a5c76749e18512421a4eed5030a4123ee4f09587210520d61bd82e88f9f0fdc030458187260e8c2c0476b947a2cfc46f8b328bff0ed43a2458183aa16040ee4561946e28e40b98a428abb22ac8e290868a1738c417c8e2a879f3b4c79282491c510e9e4ee927480c310fc1d3806084730ba406b40618472274c03082390bb60f3c2dc90df223e10ec1a482a1066644dc21794b91b7e0e1c265c769142240ac3188bdd18a6192c41a442f88a2528a1e7c35304710e9e20480608473018420482af0aba0004285835100c21a441d385db0a820a842c1842f03160e040fc8b451be23af40a0811f034a49e42ff81d5047217c41e7842d013623ea217c5830002199c2dc839307461b2421685df085e3c7ca5c81691b7e390c4b684771b2a286a217c541085e138c0c38d1109951576285835100c21a1c34b86910cce0e9c2ed85b90ac6090482f843b084e0abc7b187150aba07e46f881a51d45157681e8017001a00041c99085233e37dca658de1141e169c4bc81eb2575142e03083a70bb6447c2b0842710be150421d855f285a437c3e787450542373475e81dd06b641740988caf0a16309c1c943a78bb601843b580610b1e0004157806104c6176c15087450ba60e9c1a6855d070207e45a28df1034a050493c8001048a150470a8159142642346d54b4583f210bc0db90668abb0d3403085db048a098c15785d3074e0e4c1d185d30e8a000415785410aba5164312909f0a0640842f889b28abb0a841fa8daa874f00042a085b9074e0b2c16485df0aba07640ef80db236a1c741c98b452852408421d8d951d55423640486729c2b38546ae4ebd9aba249c70ad29719f936ae6b390cf1c864a5c7058e15263130fe75e8e24955b566c5564a69a6c21f941638daa80c301841a9834907660ed41c483a114d2389481b841102aa4fb406b94590c4a1412534c06106a60d241ab8389070e0dec15085b91b9610ec5a7908d14d230fa33dcb4d1b9607d427e8845111a540c33d864b1631423696c8aa6a10f24641644a9d953a31ca534cb6316ba13545564a6195262a54530817314d118a6a538628996b42142a88cb50241420e86682cea0ff381417b8e1a9f3f3e7c7de81bd1c41380e018803b1c050d3e136834f268d02f65868b3316964a9c51e4061855e018205bc0b7017a009a83bc0b7017a41da83cc31926c141de0fc8993141d018621f8060a0db3b5c31f494d929a09b2119ca0720b9018603082330d264022694d1152732146445b4061a0da08cc1509077048a09b46fb90cf1a520fcc06b8de110ca0eec94b83d31d923adc7058e6d00c23b1283bc4990666373c71280d7063212a41ad506d82aa08ca831d2971acd414e94b8f8a8a433b4c94b8f98879f359cae28e430a420f3a030c05300c134a671b92971c9d30fe61f906a936b0b240ec81df13690b8e4ac82e298cf1a9412145a7986a2a0460e87df1899148691e8d28846708cc2ed8521069a09b483691b5046240bc2d3953f28d1169e38a871b21ea0e4c1bc909f21f251a2290c2330092176c00085211eb238946338f1e8a43) (ReplayFast.packedGroup 6 0x10ba11cc06100d20d5c000823902a2055c03f8083087e10ec2af423980d212a41a885b908220f6c11c8b4b167e28f40d88f2c8e4728c4167452f85aa3b221f2cb73173e2e840b98b7a86d752e43e294a28587516406b41e981220372034c52f0dea14bc034800106b60e9416181e90a82217ca168a0713510b0e034835b074a0184297843b066616e4000806f02ae054403f8083084e10fc66289fb1dd6035c37489a9071e0dac4f685df113a169c82a80c702e217bc79c80ab1e0907a6034835b026207a4297843b066616e400084110586173c2ea83e5156a4f343e3856d227e1c744d7852908ca177c81f85a70bde3eec7e38fc30cda22822f7d4cd09a2531c62943e59c4a0f942e9c4511b9d0b0e0f4841100d20d6c09883a500c214bc00090f502c207e42e785d5198a1bc4374838f13521f34a6d82e119be0b0c119452f80c23964949806900c210fc21d80010a5e055c0a8807f0106157e4fd83968a5f01a4030843b03d2109c72c954f1f1a1044297814d0bde0e5c1c881a5233e2024890902721fd14be03081e900d210ec21f8df1072d10ce330875e885f00047a5406980c201a41b9c6f51b3501a60f483b507660e841a4837307160dfc374905100d2054411c80610b72157a034c1e900c2414421f89790e3601a40a28433101a532c3db845080d310440b0880500d10dce030834903d20ecc1d08001087e553c7c68e590e2e14bc58f81510282104411c842f06fa047c0d2811d1fba540c1b98d5f0ba60152217c5b9085d14be0f480612a9e3e3438b8427087e10ec2dc80010a5e051403f808313f60e548cf842f299e1c8c38d880d0f6f35ac26c8a7f0156321a391c3950e460b2c3b5c36901ad1c8e3db8e5d22a6330c5cc45d3a5ee3c921b9caf716122bd40b98b06847331b420841e9887e102424c833303d20dcc0aa86f504710dce0f4840b081201842dc83a107161d041d986f506fe0d240aa80d714d2174a0f4c40903d2018424c833302aa366c11cce77277a373c2bc8d8683d3018472c840b081216e41d081e90e1a1c54a19854707660d240aa837306fa08e21b9c39506e610be75589dc86e73894282836b01ad07a61da81e900c210ec72c8f8d081610241b980611f1a0ecc2dc8395069210bc2e9ce250abf3aac57e41e9876a018421d8e591f1a102c20481e906e70d241b941e9876601841d08e591f1a43b41ca81e91c4a419a217c241001a006406d89f720e10dce2528cbd0cca33220f4c23d1b3a0c841b940618bb607a4030858f283607a41ac806083370bc47b34061885e1c8c0f4808504e6161c2a080611e5243c4157947f0abe086c10c8115056616e400084270876028c45b903d0b4e066c7b0899283371aac2dc903f016a066c8d68c548abf086c10c808521e23ca48e981fd214609cc386902f19e510be03081e90e4615ea030c1e9081635a41fe806083d3176c217840d03d1146e843815883d310bc2af858307ea0ffc28d85410e460acc15785b90002174c213843b13ca26e43b589a302ca43c47948cad116e028c52e8a8b0d1243dc0f48393059207e408f898495170a84675906b1ec636ac93c838115152976816947d2399268e3b58001085e157c2c189e50a361c8c15784f92ae205948788167035a0e4c87b8cdf19d60b847b1476b93a6157e217851b0a821c8c88f90df00ee36fc2af90ed236605948418b17163e08aa28dc4a9085e1c8c2a0840f1b7e100c1508fa113b910be2ed8b290e46297421784a90d42151c4e9808300fe01bc15982af0002174c21389b90d461ca428d951914521daa28dc00113461a8477790fb13a6146a594ca5d085e01fc39184a921f63bbc79b86a113a6020c15982af0002109c4d1851b8a36553411f45a19c9a3b047a08f7d0b423de228dc01520e20e4c28d905e94bb29742178401054218f44ee4a5d885e01fc20587231e6e297404182b3055e0004213843b13462ca41c080150bb2057a594c5b90726467c31e8a8b121a228257dc71b205d2976217840b010601fc39182b3055e00041c3837b03fa0edc394870914ba109c21d89a313da058c08a8afb0ec2226a57dcdcb155a2ca446b8b59121d29760fe83b70e1a01bc0008f37084e268c0b185d9133640bc08280c70c7a226c52e890d142231644fa8c548bb346c47ff930c885f176c57d8723055e10bc2548f291dde40bc25481650d4243ec878843708224f34a8c87ab06f20e4c0fc81672a9a01a2217c72303822bec8468cad1e5243c415782a10002174c2ec8437085e44dc4bd902113ca0e4ca148cdea11b0a849d983fd13b92bee0fe89d30e460e240e090832766354421b8afaa1070e1c1c489d30876419ea818d8b1f8d417e1d182cd048207640e881df0a320de458f8162a06b01fc507502b8d22452a804c9e913721d7a7d0cd51223d3e7e7cf8eca9e8f42141214d49895205fa235c2c1133905fe2c786a0822727240894023804605fa0c0c18108d51f3e03187ce9a7f34fc6a44ca383b2328a715c5af1c5525261068948930b08244c24ddb8d86376a659c70b196534562888d14809b0e8c0264f3983da46ea42dc04310b537d61ce8df49aef1cfc6bb4ab787422ada661cc011b06454c0558c3518a24a846254ba78bc2178c4274ab5a1be1a92269cbaf174e134c55a4ae58a820d9a4dac9b50a22445254eca9d15d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163c7a8c6a121f643dc0c147d783f20e8c0bd84a9023a047c4d281b7012a0264148828d113a1f5c7a849a5800213bc4d24f51934604a27a5cd6306f10f161e281bc9e7b02fc0474f3385a244ea1bbc4f306ed3cc61ce839916dd3c5601a824b1d493bae12085191e793b86356872f099e3d448de49d18a5a15c44e84ed783a2077c0b14ebd8a8e06fca1989bf1b353aae0a78f329d3b14cc73ac25700a632ca739c11d1f6539a60d9814d02823cc2730d09927fd38fe43495249b8707741e4922912fd36ae9e184449b2348a431f897f0c36370a6b2d55d12392ea69f893cd26fd1af635e91da95e346348724a29823a4af219bc33714512a6e02882491965242628b850f24522422549cca71525260e10d82190dce48a475848898df6260c35e86bb11112a4e69581ba9307260c37d4a8da51a38ac0ee486da66621b468741fb8a9201a40fd4515892a1244385871309921f020fdc5d50a8e150435081fb087e16e421d84270a2a0e548cf8a9d1aca2a345588a2f15da2bc48578ae8951b2ea45498a9b25962a325d4c1ed01562ea45d692bb176135967308e6905fe38fa5ffc0851abd14562a3854112190db653f80ab09b107ee2a480690a8e150435081fb121a2e7a0fdc5470a821a846b2838b06fa2ffc6b2843f0876364428a815f03f60e841b68d6097ff24345ff4d918a82357a6b2c5470a8216e4350890d2081358609f871c86ef0ddc08644578a22143422b4d5f84e604a26aed09f25e24a1269ed28d2155233675f88cd1e2934ee74082d51f3934ce78582ed003a2ca24c0c2591301254642687f112a127462f989d09a3f14d4316908a9a3318f437388f69a2305fc0944cff870246e25aecb5d0e7239d25aecb5b0e662d72283ce491de6141c1734bf785ce0ba400e8bf699eb166c1424cf387be45ac6894ceda92624d23b4c769072d337615a828d0725336e491919f0729334e567906c95f741cc2498afb268d33266648151198533260a894a3048a52e46648d6f096e19dc18c810528b2003443481ad024133262b190b0998752dca514cbd83ba0c743f24cb3805e425a5b0c20b12e22d82636c11f023a082c01389c91fc52d8614e829b12321eca5acc3ff00d12ca602d80dc960f3dcc70d82571d7d2b9621b8068956b21a44a147d186421f42559c70b2b1d2a2e2d9829a94d3334419847a787821e9a3b4c2ad0ed1297e2cd94b48d1f1a3c76e41e7834a079a344d14b141a1a2476b4a5d86d20422285d2970a151c06380867886530ca473991cc9463153466e446388c62bf2503d4c50d4127c62668f0480eb014403a49eba25e33fa4f2c5db1dc2111219bc33f066e2f4a4d9c08b08351f1e2cd87c6935f2d24a4c8b329347347c139498599ea405a4bcc6ef13e124ee104806b004d23de65981dc914331541a08c1e910b2d8437d4845867e0cdc5b740578a1a015a1bac6cb06e91fa635f93fa8fab2e6ca4c8b8486eb491c978409d813a0dd45fb8f0a8fa3460c0ee47cd9ac221123e3c53519d901d697f80748f6f4b547c3410f821e1112130c26105691d7e38987091d391c9e978893a8d8f34cc768852d1d9d130e978910d053a1b1c261469ba90223dc6ee462799fa355417b8cd88bef075c1cb839306f2082c146897089a72acc26945ef8c96297a2aecd3f0ecd10be6c88b02878b2c0458184cf16110e9e66d87e886d70f1476185331f290bbe7d1909b1e4104dea708ece8147379c09b406980d2021405140ad9c0a344471440a385de1bd42fb82ef00d2000434d80ad06d60bbc37486f10d3610ec034834d06a602b403080a3026616e41998001082209b41f3894d26921c742e785d5084e0e3c81f90210cbe467c84f85df0b4e17bcae440a3815a1a6c1778069000246d487a9559087e012437886e901460dae2c683f50b9e0e9a051d13700d20bbc000841104da25342e785d5084e27ac624865f1a2a460c05140ad8d360bbc0348353069a0184199855d0282053437886e90e4e098c05691f5267210ba056c6f10dd21c9c2c6843b00c216e400084830b9e189c056909f24f251642798695070a0da42ef85a7207e0dac82a85ef0faa321a393c41104da4d24393455d8d360bbc21d806906a6018400095590de21ba4393858d04c6173c21f862715ca01246f884f3071e05641b4855c8e4f104413688050d4a0fa234dc2ef00d20d3420484a502b60554136821b04321bc4374844101ae29a4a2c836913661de2313d0cf048a09b41fa8d6700aa390c7ef42ef80c2396468c82ef0bef0d6403442ef80c210fc213843b05de39642dc85f707220e5c8cf8df12242169c826855e8bef018421d843f07220e5c0bd8cbc85df0d4c03441138cda1a6a056cae50a521104136408f8002009c08980c480d308e4206806904720ccc333856f0a821a443438697011e00044e282ef0b06173c294860100c2433c36785b9087e10ec213905b124e07742ef80ad0c4e130c2d3855f0c6a22143fe83cd0fa23e4a2afcfb11f8e12b47dc40ada19e359c02a8e9b2b8a0f34721808b0ffe45143b78ed31f8e02b41078b850bee2e72217cd3b1d790bbe1ab8068811f15040308a091cb2334c25785a90e4e0e8c10c8d5d04060eec6c28c8f1a7a359402894dd0062023c3fa874701de0bbc6aa82f919f908e621786f5047110be03484a90472194c63b86550baa) (ReplayFast.packedGroup 6 0x2b8ca71474b89aa1df2195d13f06551c66013880912a636a428a46bd8172009a347c5370db5189e39d91c8878f17b435e41db814a10e438c81db19fa4da46c24285924e0544641400390b2217482c8763050a000c03c41db8432076c313874b0f4a33f46bd8d59191e1a3c33383c7221e1a2a3d2c74b02a235623a5c62703b60e941d083330e96054c77e8b168e97076c1998cad074a0e842548b168c4f189c3a58691081a32b23a5c627081a076c656868f874a1eac10c821b0e3e0e8482e46278d1e076e31383a50f56076a221c44300d1076e99d81db074206cc4774627887209141508e148a0b3b3472a82a91f890efe12887a522110b6e35882db248109de0518470812f000483b4065811e01940fc84a9245a25ac3468097071a141431391b52a7a54fc097812d04ee000416482cf051251a41ec802684ef09dc25486272ab201744b581f9245a0194047868d012e0e342828061266e0a843338e25056a3a549ac8cff010e25546fb820312c63b3c7368ebf1da23b1c705855501ea14b41df80510e9615f24b1c95f0a663c5454d8dfa8c4f09dc04b82a100ca199c313821919fa32e478a8d7a8c4f0004041807f04ee07e44fd808f028a025c1c6806100ba0f0c31389bf28da194e16282b48c4f1864aad84dd0d991416282954d2239141610d8219206e07e487a84110a0a1864ab044eb8a5a44421e1c1f90002020c03f8145035227ea1d6c2f71c9509de0618097811e25ac1ab806500ba07e4254922d266e189c1c88ea1137e194c00086391316510c3468d930dea1bdc4af83ad012e3a4417b8b0d164a09dc57e43ad831639b475f8ed101ea14b410b8de5080210e46f840978d1a336473d8e8b137e262c6c994431d2239e41528af505a62bda047c4a902ca25ac0fc8163025e1004041812d00ca3bbc91689d3011e0a844cd901f1e6e0cdc4cb408f80ca12a4350805d03f2058c4e987d7012d0196254808f00c9025e6e286f707210196254840d03f20194916805d2ab2042406b4065895210348da405d83f212a4032805d012e0a462068160812f017403284a90522059404b81f9245a0e8c00086c9085a05942e481df074607e406b901d14ba0b243c6429180ca025c0a28ed8812f017403284a9011f1a44206816480bb0e040fc84a900ca48b404786a121f6058c0ef809702ca0174777837d070a0da4aad954d052227dca2782e5866e378a148c00f0102268414d409782f63d2a047c0650522035c1c08097028a1ecc1d186830d1a023c166c0991519023e0bd835707020e8c0fc8065070a3af40478e49037613341998f04811f1a34341809707020a440fc8065028a1ecc0bd83a309ca00fc048808f151a332c40694ec852307e42548065245a025c1c2817b07460d5c14882e50702144428f85dd0a3e07e404184e506660004013895b0376141c4f8429186b2025c25481f900ca48b41758357213e409c1c08369080201a477683f701de05143d98385018e01bc199818b05220eb41668e6d042e3b0a1d6ce83042e3e3a166c2cd1f22351c23c8ba5149e25945c342cd85aa3a1473c8e8b08f236841528ba3149e35945c342919a763e2a04bc09709520194a9e812f236a0d640fc922d02f60e8c71282cd1962258c1ec88ae84732a0c9158a72812f12a403283812a7a04b409791b506ae0d6419981f9245a0e8c0008097078608e480e858106ee146428f85110ca61ca44c782cf05222be45198b09160a2c0c579802507590a460008fa90a0d08e611c8097895201940fc922d2a7a04b4a32809706ae12a4032838106b207e4916953d025a1a34097953f236a05ec1d182910a0a0dc41664291870a0ccc1d18f3115ea2be457f8a3316122c1432881f309d61cc41d587e70522177c38a88550d562c046c684dd1de10a464df82cf0d4e53ac579423980ca035a04bc4a900ca54f40008239012e0a444b88a0b07b20122505c4a900ca54f43ebc0011f5108e6150838509520194a9e817b00020de466f95690e261c245058fa91c91025e1c2806501ae55341d18e95054233042f889be80cb12a40bd83a303f2000408e811f012e0ccc0a8835906ae0d440a087b3123232c403282751fba541c11c8381281a16d428b850f0a3e3a547128ddb163e0e140db8b4b2b921b166008b0d0d134a9c59943c581164cd211cc09702821ecc032811f023a24641d18381013238ac545842c80cb07e404b835906a20e8c0bd811f023a05043d98919196200041ab81510952199c1c28381036606dc11c899300ca541c6ca86c5163e35fcab487130e12282c72486891c4a0f12362c1b71b2a0e040d9838502f60e8c00086670a32147c28890f719be1b1471283c3078a263c28346c58d8a0e8c3c6842c8473025c1a881b7023e04740a087b312320d641ab838103660e140fc83a302f632c40a8809b04721a5c3448cdf0f1a13ca344c0010d9235fa11cce25047210dc2a3ce4915f908e611c8444812f047c08e84a902f60e8c0fc8001036e269400b8f610a46358404f80910d12546489d865905c2025c50386a10a96151c2224689874605ec7b08523036e07e4254811d023e2694048838106fa000404f80171ac21f5c1c28f51080e3d8c4888ce90d113d8e1d18001030640e428c851f0a221874675898f08893d863eb81f9074605ec254811d023e269481683810252)) (q (ReplayFast.packedGroup 6 0x60e7e08ecb096e0c0c58f8e84817b02f42548c76817b1cfc2e680010c7218dc326833306b20d5c34287151316364c02c818304ea02f20c1c1db0c9a0d642e6873f0d0a1c5431c86370002262c6c980590d261aa402e818319aa1b3492f8afd1c922a2c94a90f48d9b51947d985468d5319341ac85cd0e7e1a1438a86390c6e00044c58d9300b2177c57285cd266e0d5c1ac83330d9e0e3c0c586a91c922a2c03246a995f228cc5828af315ee2bd48df873b254e472416983bf1d7d1a160ed864d0d263a844df40fd801e03f2326c4a92b1903ee0ed80fa8c5301043b04615800215622e6c9d30002173402e8559072d173600085590721171e02e83908ae712a40b245498a9201a4139447f83b6173214ec1db1a161b9c815429983b60a7414c8d1b01b20d2a177c00f05dd0fc60ed88391a9d0f8e0ed81f912950bbe00e89e08567135444c427180220b7c6ef422d83b6140c22082708323076c2d786e71bb20d8c74a8d5e80f747345f040599c4a3cdc02d8059032252b41168e3b1d9e0574a67818d06063d3c7e483a300720f4c3fc907d0dc21fd417b8c690b360fdc39687491e42080c6bc8d7d05de3e8c23c847f00f64f4435485e50db1064602d8191086e3e520c8cf37079601a202dc22d1c4a3cdc037815d299e063402c805b1ad638ec1b5806900660f4c3fc907d0ff620c43ff876f0fea41641f180891c92399c4b182831aea02bc066857913ea128202dc43903b6389479b895b007e06340a280011c760dac0c8818b1dfe085c02d8c828323076c1b58e251e6e0574a678e3b031a00ec1e987f920fa1fec41887f520b20eec4ad805907c64a5415082b31cce166c6348d0f032215e42b982d5042e127c64c800901e603d4326862f0d5233d430a87e306c90f8e789824b1d6d06460ed8e251e6e256c94a82b31cce0a841b5815d299e38ec0c6803b07a61fec41893c70b8e15e4250843d09aa397202cc1db0322389479b848f02ae05446c38e3101ae092c2aa886b06d20f8c02c829f0a3e34ca1f1c03f055a0ac4342910d0ea508b62008e24832308b41f182ad032208b487581db07c60ab46b582af05423cdc11682451c4a123c0c680011cba0fc464d89611bba08cc295854b12c638ea1f8c1db07c60ab47128f37091e0abc1169229131d0f8e0ed822d1e6e389424783e324520a6a1f1c22d245208b431e81db1c4a3cdc247829d045a0e1494a8190845b076c7128f37091e05140ab868d0d063a54116853f12162a34167422d83b6389479b8e9506ae0544116894f06de3704167871513ce01941c9422d83b6389479b848f1652076c0ec848f0d1a1a0c1168e9506ae055c0a88287058a1abc4df86e70d9a56941c9422d83b600fc1568807151a253a110c6f7072e0a1c690419180b206446b5818d0066389479b815d299e05441ee895f1d22399c75f852d01ea43ac72e8195042e046c761877b07e2152c41094211de906460ed8e251e6e055c30e836905d23c2c1a8831d058a25e431e40599c4a3cdc0a8876b03b6389479b848f028a055c0a8805912160a74946851f01ae076c65e870b076a4edc1c88a19195d01660ed8e251e6e020c03f8629031a055c0a8806100b2194c5a9418d9c4a3cdc0a88d971d11016671283f71ad600cc71280610d8e0b3c0638f3700fe18a415b8151031a100471d83d30fea361c7189049045a092c02c418d9c4a018436380ef080200cc7128f3702a23ff471d83d3042e1fd46c38e3101ae06340c887490496155411082d11d8a23cc1f14aed894a11c2314c1db0c5129760b98aec92c706544b147af8cda3a3233dc5370f5e21e229fc1db14b914ce1cc839f17710efe01a853910d90e962aa83be874714e42998fc8874314fc7684285819a07fa10cc47919d1076e67081db197e36120edccfd050a076c69f8d3b197200d466c8d7b0c1e1e643a483a31ab233fc10c821b074a0e842a5815528420d6c6b792b70cf532fe67e8cbf26d134ee10c8cd91af6076c65c86671e2933661ff8cfe87470e8c1d28d611aaa4cdc6b08d55197e34ec66c4d6185e233f269dc3011b09345603082b499ff33fc670ccd91a2a33846c2830319f934566aa82f719f933fe14281db1a7e3852674d3532649337e28186a299831ceca1e4cada5a2046a431c25110c5323e24d94d8990703bc0134c2d9e6a343a03dc3bd00f52ad618f8cb0857f179c15f48e78e66239a380c6fd0e01216e8958c768a4f147c29342cd83b6216a0f2c1e505992a2e0ed8e688e3f1c7c55a48a595162292514c12d145111ae031846a9747090428c82090a1a373411d4ba183ee36f25c3d02518592c9e1228dbe869f0d3c1394b1b84163f724eac54b13a916c637185b09603397c72445278a4e3452241c1db0905147628e8ffe8cff150c33f4aff8e7e10cc4f4c9e921552b8e42090c5109a0e7c3c882bf02464862383c39d0e56192c3834a5d90720a6a505cdcb09362c6c5aa8173164d27ce88789f293f7011c82243678b1a0d9a15cd0c50571197e2ea897d0cbd16962d285f093ef2ac45d084d5173527c6042953c934300a40628df6931f375415a4965a1f63bbc2db496380660f4c3ff87830962002408d4955a70a443cab3492784b219d488845cd8b9a10b4094485d8a662a6a42cc2f11eed200e0298803264d1aae35584cf1b011e960ed8eaa8efb) (q (ReplayFast.packedGroup 6 0x2c2a3dcc7b916ae2d6c596919316251ee69d287e70fb21ee49828a388f731ee48508b0e923f110c76c46bd871a0e2c35e871b1db202f41ad42c383f20b0c0dd46bd870a1af2469c4e10df51e5e3f282408d7b1e3c06b46b9871a2e6c1c5838d170a0e3495587e70fb2035c34bc38516f60b4484c90a120762e62340c0010d791946094858f1abd19168038ee305f23f52319c1f9222e228c099810a859b05040a682cc8a53150c35785288c2307f497c45f3894a379a2e0d42f1bf916969e08761070a017431e459fa0de4d02276c53107a5139e27684e7186d12ce81586ef053911fe1ff8fe688e3250c7514405a31654f21f0c00d002e40d21a2c91d288232a2111c1f329e10856032863c81d3000448c828901d104ee000811f027e0f8a040c001010201f41f140e992e20752064cc1b183a2fc49708bd280e72f2406489d3177201cc1ac8351161a2ecc0748bc3226e231c11e83f500b103a652c81f30e760ccc1d787eb0fa60324114945525ca2ed410d80590ade1a1c34b86c90036177c0ee4073979203244e98bb90e7612a40398b0d010a25ac2c7948d11a6085410d934717660cd446380e880e72f2406489d317721cec254824500e6016410d93cd02760cfc074cbc314b203244e98bb903e60ebc7bd8f810fd611e43e98f7f25ca11c4111407394b203244e98bb903e603a40308bc90ade10341fa83ff067e4eac00d8e1d1f0e3dec7bc85e300e201cc1f085370809088e89d8bb2842b53dc3b0913a81d32f1c06480e9179a1cfc2e68bc9095229641148bbf042a02f438986550aae088c042834506b209bc21a8c66868b02f438990ab0d06357a111cb0d1b26016210ac73f0ade10342c1858f138a142423f8129151a13342d28c7881d32f2439c8a5909ce03242e68bb3073a2dac8eb85c3157601745da86ad177e1794796921707b619143289451178503265e5822317720d045e482231772296448e87ed10ee03243da8bbe81932f241118bb9068a2dac5e38bcb14b224cc24d8bc30932139c48e87ef0eee1fac3e987cb0fce07cc29987330b8216f431985790ae219ac33685f3161a21540648a5903f22aec4fe80cf177d0326042896f12e62964a2692f9069a04545d9830b061224c410a82a90c2203a43cb80cb0192002a1a2cbbf14b22f245e384b304462ee45e58345161a02141a0891d126622649d587eb0932133433687cb018653dc1c08df117662ed408a8d0689672f242598bcb0b3e2c342bc863394b22f241118bb927562efa2cfcbc904462ee452c84b3123a1fb443b87e70fb22aec150853317961ccc4b789730c660d345d9864b0b3e2f345e384e707062ed40b782d306ca1c0c50089d1293d167e111859f177118ce0428bb914b224743f7881d10922aec2cf8bcd178e24cc8ac9575093213345e290f122fe472c5df459f94b254c45e344b384462ee41a08bca84472f245e5896f12e629645e38681161a247c199834917662efc325839d0af207d427387330bca23746f989070a124184015887510f601c43e9888d103a24c433c8dc9230e18cc316808b0966167c111875525fa1ae248fcbcb17921a04586857914b207d40fe834310562f0ca26806f120e2efa340ca5917960d4c0fe8085289a2f0c24d9511108e21dc421888103ea474c3a08bcd0c7a502c61586811f822ecc5b584091136247c1c3948d0ec1016e2b7805a9a37009c23388ea8aff15fc402494b8fca252a68cd3af18b1342e2e1917499830afc8638cc09a0b51446434cff86d232aa67ec539212240a2674ce8b19cf3b44670c3031f99337e8258d0e99b32ac40f781ed1491335641c928c99a70c643124cbf967e2d2c59995571479197e32f824704aa3cea32fcf0d049e3aca0edc1db0cbd2ad60ed8ab4997b076c66f494f83b6253a65cc1db1dd51c660ed8718934b076c4d243c383b60f0a4adc1db12b5027e0ed809e8997076c265483983b620e265ac1db1a3132c60ed8dc28a2b076c28a4caf83b638fa655c1db19790dde0ed83769937076c74b4c8383b6334a3e8c1db0fa131b60ed8c6c83cf076c0f348f783b623da04ec1db013911560ed845498d7076c6ad4c5183b6339a4d1c1db134504260ed8108968b076c5a24b5383b6367258dc1db20a12c160ed8eb095e7076c65a4a8d83b6342a392c1db0e4928660ed8d0493c3076c58d49d583b627520d5c1db0355067e0ed819e93b7076c785467f83b619fa0d4c1db03511d7e0ed875e93b3076c77f49bf83b63a7a4d4c1db135126460ed8da6931f076c6a7497b83b628624bcc1db1321051e0ed814692ef076c655494b83b631aa434c1db137d20960ed8cb09013076c4bd480583b625da3f2c1db10d11f760ed88088f83076c402448f83b6123a1e4c1db07911e3e0ed87e48ef7076c3ee477983b61f023b5c1db0f1d1d9e0ed87788ea7076c3b3410b83b6042a387c1db0e1d1abe0ed86ae8c8f076c323455183b61542370c1db1049148e0ed85228a07076c28144f383b613ca277c1db09dd13960ed84e4885b076c21643d583b60f521b1c1db06c50d2e0ed834a83c7076c0f141dd83b607720eac1db03a91b6620083fd0251082e0ed820b1e8510c6271843113b51b366c1915313b23142354c0530db51a4e9948d8883030074914863f03021082342ce6d1d023a2470283a31ce919360ed8839053d) (ReplayFast.packedGroup 6 0x1b9c0ee815903aa1c3c1c2834d266e06cc0c18085236a09b424587e51e79060e02286ef069a0d6465a415986b20d340a281331a8219942b5826c827704ec69a8ec2827700f401c8e7e821702640d9810b010a228a085c13b013313840fc838d008a02640408359070a48a40858a931c91042e2708099071a060c24c838b0fa902660fc8045023a047c04c83592452015c08581e7123217c2085c38d023a047c04c8141008a0d6491480b302aa05441a690710dde015c50c89d518ce09b2059c1f910722d8204cc045070a07e41c686ef0dce069404c8e49016601a4a21890b027e311a059c26b04e640cc2914099808a1b9c37780990e3601a4a0d4099834a011437386ef023e16940fc838d00020e2c8e681dd010a091413989a30a8617b4804934d08fd01a61b18a18808b0e3427082b101320e140d9800100d202cc0ac8c79225601141c58245045a3f9c3498b01269a026403480b3036608b422281ad034a042c04d889c845b0ffc2008272821701a40598045013244ac0858001132506be4a48dde821706b40d284cb046a268a04cc045016601a4000947f0b9e1bc40d281ad0dd22c146628976808b0e341c284e1016601a4000809918f2011408582ca808b01a405984e1070a026488684df045a01140428632808b01a4059800109c20e1404c8159221a08b404081f915260a540d788bb008a0e2c1484045800201140428fd2845b06cc0d2811d023e2464291844507fe09ca04cc099045a02640fc80010e361c3438a82b10366069408e811f210e345c23d42b181663b62040c1f9037637140ec8081224908b60598069000226f4085d02f0462077c06c8085200102660d781f909c202cc0348001071616ac88682b1013234ac26f81bb0a46042437486f10dc2042c139822d188e1504402843705232f846b841af83f213840598069000204c492193030cba198441c912b070a175c2d141598e7e2222059c159016601a41a684e10585060e6e281f902c206ec0ec808082b30e140ac813b03be110c0d381af071a02cc034818b087226146f0818307e627c20c1c3cd0fea41241dd8ea9030638c41318319206632846c38ce905ce18042a980ef042e326473c4183848a4e0c15b81df0ef600641a682e682b302cc06b413b80023ea44ec413980a24d5a059c06900022b947f98155027202cc63b413982aa2b940d281ad070a0e347f981b300d20d3408e811f0282079c0a889190ea604e472483ff04da253432392750a32321c0c14139871a05045728385035a047408f81e712321d4c0008155034a13847f981b300d20914222809b13261f747248d05294502ce2c585850d0e06dc6284069827202cc0348437027102ce0ac838b071a02cc09bcda30b9a21146dc8af881670e3409c813b070a02643788137052205640c58f411d823e247268089006a02cc3b787ff12423de41158047020a1c949ec89190f190a460d98136827704dc1df838d026e07e408f876b0252132c09d4159871a04dc0ac81a505ae148c14842d7870a04dc09c81b302b20e3404c82d7023a0c6a04cc0990b450c6e1c2831b026e04e4378872513521ba40d281ad02b200041c5811f123206ac8988557162d0c6e0ac813707160e140d681a506360754098927904561c3438d8b1712f21a7a18dc137034a06b40d987150e1a1c6c0ac8139071a00041c581df1c56100c16b832f162e047408f851b0d39056609c838d026e00041c5831b0e361c3438a8385036606b40d283c503be38ac201811d023e055484387c502b231dc02c835b027a1142201c47b03550f1609b83bf835a079a18dc139135200041c5831b0aae0d6a18dc9a90002331209cc38d026e06cc09c8385035a0c6c72481e7023a047c0a089190ab90c6e09b81b7225606b409c838d07162bf45cd8b8525561f9c86287d90d2e079c08e811f028224640398b931b5e086c19894d4827304dc0d9838d07161b3c0c5838502720c6c39f8da31d823e247c38e4d006a14f41df8f41221a3df41e29064863704e409b81b722560e34000838b0df60c6c6d189c50d390c6e09b8385036e31e4392822a852325e40944139826e06dc89581a5035a0e140d9838d00020e2c72488cb221a04e439f869d0d3e100c2224139962e04c444e813901b61c7209bced909c20a440fc838d026e1ae41c28dc503760a8c0bc80691c9234f442f8a92852307e409b8001071606e40d3844305222274686835a852304dc14881f903be0244594840902c10a460dc81f9026e110c63c8d2d08120a42151c407267d04de06b8ed9071604dc386873f070a0a8c2e9859d035e0ccc1ad831b20f2276438780591652101424c8dce8b3b0b2c2ce8ed88ba70a8c0d7838b071a0e1409b870b0e7e4ca4653851f01ae426417489db03be0b0402c832f06660ddea1d85d2854704dc35c838d0e161c343798b0103f206ec0ec809d01ad04de09b86bd070a0e340fc813119aa20e42d188d2826f236c1bb86bd0d7239246b6813705461be43d381f9060206ec16b81d907851e9e35c82a31ada0c341c28df701ae1ee41818c27213238dc75b8e0b04061554764808900a21e9c94848db8d7a1ee402c43778d7a1ae41c2838b035e06e41bb87b981ae0c6476c4377814a016448f8c790df61a9c35f89010596035c76c88ff05a20ddc06387b914762c8c59c8b3511b6)))) (q (q (ReplayFast.packedGroup 6 0x1641a4838f1de60d3457e420d82f2060c38d80450c3a06ec917819100921bd42088d5f041a0164136821d276e04d42a3421d8c3a06ec917804902f2357c0c1871b03221044106826d21464cdc1bf835a841b0c64432913f25b6124a0c1c61d037648bc0c8817900921bbc37381e7030610446af831d19fe32ac3d5837f06b625348da902e83071bd430e81bb245e1bbc0f38045041a1bdc4848057032205e402486e70c5204d40428183266e427c47b85070e2e0da41bf90271b4601647814183863a198c193832502c6016441f8451280a060a0ddc17900921bbc37a86e70c3a06ec2e288690f564cdc175836906fe006409a8ef30af6171464e89bf08c506ee024817903761c6c05e41bb8d22103432841918dea06420bcc6f503220e0c37b95a70dea04d46d582b4828f00742d6844480931bd40bc8011267a04d40c881bb0c3a4a2c37786e70262051c0e8945b043a08a40aa815d00910876192847a828f25e40a3804883771bd430e82eb002205e60c881350c3a1bdc22281bb0a1e05e41758d5d003a10820bcc1bb0a86064409a86f7088a1264377817907060dfc10e8b4503ce0c94205826f1c123bcc59d421d8dee04d40c88445037605e416f83830a861874945871b08162b3c48c93030ece070410e41798dee1bbc30e82ed2b4e05e20ddc6f7026a0644222861d0dde1b9c10681bb05d6357400e85ad196106ee30e81ba843b3bcc57e41918c3a0644174854b037708342ac863e83230da42a586e7041a06440f3897f084616da0c8c61d0706152c38d863f07fe02f209ac1910c72150c022813507063ecc30e82eb06fe0da4052928b0dee1bbc37381bb06320c944c183232486079c20182c7043a20340e08cbe843b07ac6ca8cbf1b3e07040a383768377150c1c18fb30c3a0bac1bf8369014a1bbc02c81bb168a09ac65f41bb8a8601647d980a5159e421c01f826d197d064630e8045026a0e0c7d982eb0b9a18fa09ac191008a187417684291f660e2415682e9026a006405286ef0dce083410e838503760cbc38d86610b6e14a479b8cbe870b0874022861d05da3ecc156842903220e2417481350dee569c84c80a525161bbc373820d078e10cc57f8f4504520c9420185c103d632fc0e08d9f08160dde1bb92c91f010dde26c8a7f01ce1dd442387ed06ee0cfc1d54377a99a307c5018c2084532564197421d808a18741768fb3085206441c482e921321bbc373833319420c7465584b300b208741e389e706ed0876a8c8c828377110411f41918c3a0ba40c881bb0632506a0ddc34d04d50646022861d05da10a47d982ad05d24f04106854319a2435c18c8d690af5060694b8ed082f300742108ebb0a1e06020bbd0432a21026615b8229131501f67d48162808b026405281f900fa0e34022838b02f218741c293bf266e276c0bb812d0b9a031c91786ef0dce064438d8403236601641998a3d16662d741114191843a0e340228179070a4efc30e93370b9a1b9c377922f003a004403e80010716079c655832511f23cdc24c89ae82f302640fc807d071a01141c581790c3606442ae835b245e04c437786e7034e06ec331832100b211444d741bb880641720c8c21d00fa0e2c172821d03f204c4a77840b02c505e61c6838b070a026410e81f900fa011451481791bc60cdc2e691cd29de44c433092290e3600fc8d88ca720e105e61c680450aba0e2c04c80a503f201f4022835b0262276406381d902f21c7c38587130e3601a402c8a3d16662d748e3417983b2015c82e8b53058e079a04cc21d03f2159c03e838d008a18ac1c5809903761ecc0ea817d02ee40540bc93bf03ce242c72481371bc62dec5cc8b85173640943f387d924fa2dcc1a88b9f19ee50ec5cb417983f2011430b821d013206ec3d989db00fa0e2c1c6856703aa05e437b8191001a10bc72481371bc61a0c31f854b07860122217c71b0e261c2c5498fdb137e48a20c8c0450dee1c6c10e809903f206ec0ea817902ee1ecc2b3838d085e392454987532452275c0c8442f808a07e430b821d013206ec3d989db00fa0e2c1c6870b0e261c6c03481371bc61a0c1ad86630642321c198c0591b9d06ee0ec86f7037508761c6807d0b0a047c08e81f9008a06cc2d2858b070a04542b3807d071a0114315838b0dde1b9c0f381a50806177c48590870662392409b859d043a2da45bc88f116dd087610e8a51085e35345b6421da04a1fac3e583090616168c1698b67043a291a2d1d0250fce431439e8b71148a2d9446f82490eb5167609b8b0315f22bd457b90250f92341a2c5c11f008a06cc1c2838d00fa161408e81f90ace1c2c389871b00d206940ea891903561d4c02c85468b0b050409f81430251159e37a80448abb1a0c34880bc88e311c40d5407d808a1bd403e45419b563922273c4e70e0d146e2738ae289bf139c87e44cb89ce485a245c4e720c1110e2739308878b139c3c941cb89ce072a18dc4e70eb10b5e27387908587139c43f42b189ce2182148c4e710ad08d6273885483cf1bbc37381dc82b306cc724410b83664b3204cc6f71b8901f60f381590e3601140858099034e1b9c37781f9000201f4042826d1f5211ea03ec34d0ace09b403e81450ef5079e04c81b3081207e40008fa91b75060e41194a282b3011437386ef00d207e404c81a7008a0e3408586ef0d5e) (ReplayFast.packedGroup 6 0x91403b93d9222601546b388830fea208477a829d05f234747dc429d9eda3ddc4648f688377083494b81ba851f018415a8dab0d7e12ac4f2828b07060e241508e930dde159c281828f21fe36341f4829d048a098c10692970e2108367618e1f1f2e3e2c29c820c851f1bbc23b819f0a56150c208828f091a409c12282ab1d863e3c7b390290c26209c22e42ab87a64a5c3fa8ebf1c2e3b22147c1e7102a0c8a06ec0470086090c0cd815500821bac37986f7029a0e0c15080130022003c00684db199206241a5828f24f2037412286f7219e018415a82a108d609b41fa90630375037603082b507120d6c06e828b0ca610b4518428f89b61bdc86786f30dd601841c182a106a20d34238843101ba194c4bd8cab0ef2322c3318451119a087617c85a28337010c1218061056a0e0c1508041008e004c008800f001a08744f28dab05161afc147881505563a4c3a786ef00d2015c1b582730382267c120832b033606ea155c28f008601841c183890082011c008912b21560aac11791cd1d321444593899f169a0d0459942aba4f208aa147c06100860e0c1c48041008e09a427c8fe7051e44ac8558ff0851f01041348043056a0a2c0088e9322621d6210ec0430486018415a83830022003c37b86f304563a6410e82e70c4220548d9424380c2011c121863d219e010c150804100520044007800d051e05540a0814d19920aac6b383d30fea1d2441085870cfe0d4c45784312a06389446683f500ee0be47628ea70d3a3bd233fc2b50f1a0e4a2c3c2b521460e4c372836f133a2272155d481058e0d24173428f8c7a0ad4150822b29023a6416382e70a3e14440fe83b7053e2c9c92289dc845708ac2e08f111da5090e02182b505420104023800d13a60e4c37282c7051e0dbc4ce913b06960aac11d82430b0e09ca155c4f91fce19fc155819ba52e066a155cea71d86382c1558ece8cff0fd42c194d10cfe433c2e081ba8f1b1b941b7899d03a90c7e18f82c103a91e0617a8e388eb3004c58b811f07261d3e39f86e70e9718e4804473197460b22392d45b15e51c5671b8ec71d86202c1e847078c0e11e42304037806e375c707802b1c79155e39f855703b9186e28685190caa281a236c61b08d91be644283968c8b3abc72384011bed0bae175864489cb005c0068837100e139237ac43508211bc639b873317191ba6356927a8ccb05bc93d444188821992370c2f71c091af63dc8e308d7301844c885dc8d3f187402486408d3b3be484d46978b2e122a34ac06b0ced1a4e2a594208cfb115c8964661871218f232ed385246e13b2328c13125b518ce03f80831161183605583c48b932e8405a8aca88ff0bc47ba436d9da20be47ba42eb866617044c641df83be073c31e804508a9099617585c904560994ab982eb0b92073c0ef858f048a18f41b6837308fd0db60228c6b1bc50996ab985c9039e0994096806703be082430680b718d610240b242eb8b9255cc132836d026204b4175851105ce077c0e78d6303ae268c12280450702301c23f81b31db10db6ab985c9026204b40ef81cf1ac604cc122858f1db238cc22a81431f0239341b689968c1b0914030847e8a4b1cdc33e88930fe214922f8c423082117b601e8e02807300ec01c935c8bd7371488b45d78e6e1cc463a45d3886a3dc22e0c2ff10b1140e28187c1082116de3a78b9a8b5b1db43c081951959168e7538ec90c1a3b122cec9cd0391162e2e383968ad31894a2c894a8acf1a0c0f386370c72262a2b0c23d104a4eb46c94037806e00c401e8df88abb3f343378fc8865741ec1f485690655151e022863c8a5302142f544b389365442231c1fd06ae36cc40844319da638a454d8f24885f3ba4805424b9e4e092c7eb424f849e3ad2194c1f528890366082937a802b0ddc02f81fd000205440208015036e10bc0ec80d9058224641db8761020e1c243a08379072a10c468a40d980be00540db8151027e08ec3148328802b017c0a98151027e000406c801506fa176206cc151027e017c31480d9065208ea06cc62900be01040a9815103fa000406c80ed131e076444d83b7223a1c243a0954d098e1b34ae440d98c5204fc02f81fd1072036444d8ba288670df428e442f80822ada069c1fd0262034a10cc5530431100e26386952a9a1b0a1c5ce8d1eee0bcc77b4385974601621bbc1fd076e1d044e9863d1db108561c38afd03fa0edc3a08b4f06fa07f41db87410e1a1c2c4e9800106ee372c59591b3026245e410a8b1086ef170c1be837703fa0edc384870b13a607d485792bb099a0e145a68b2502e62c621c2d1cd213237445a3437783fa0edc3a0870d0e16274c0008a41147e290c1bb8561147246cc0988787143a0e1c5199179146a085694c871d042a1ee21bbc37b06fa28cc93b8a1c864f2d8c19c8b20864b551c30d93fc864709b482e42eda02221e47ad42df81220b32163c39329020e5a0c1c183259909be7e682a51ea508a60178e06836b06d43a58a8f09a22a5210ec4f31d31083602986db1bd632ca0ddcec31c1606463548ec483070a84085924f104505e631c8637131632120a3c2750b720a944594135803a0b7c14f40498c3a06ec37b86f5245e06440bc8049008a060c1068135043a0bac6ae8146843b18a438d821d23660c8c2bd816329ce07f4724838f1b460d748a1421d8632)) (q (ReplayFast.packedGroup 6 0x2b749328d1b09aa08541f38c5b083a0392293c92b18a512061a08c58889f1cd4aba852683b7020c68d40e589b64ddc23291371246075c35f84950e161c6c0ed86fb00d248542228411014a01bc072419b8e7e2a14067819b089e177c64281dd17be195c0958c4483370f6c24088c7188902fe05c80bf0002066c2058fd28b43011462d4585950a434c61c4527808a2b7228ec09b222d145637e87030bf9144e0f38392871f467c8d3838e89df026c4fd44af9cda095c7444493943a28fc26a8a4288e705342a8446b8dc61702219c001099a100c0d943e1810a0f82218c09b1be10f9604d8c90865f2b9447e806103fa0edc3a18d9b1db207f41db88fd00c239647c687090e16000404d839505560cbc1bc81fb095d0cbe58f8651020a0cbc851889d010a020c44f43e1813620621dfc58f00c20dca1c5c09b2a810e167028e1b05ee382a0afc09b02bd023e04d808e85b3135416c436783de13446db43238e7607cc055919b235227f43f7949900de07143c58499032e04540b242af8bca1ce4941429f92b64a5214ac09b2a7903b6041807f000225c4076816280cb026c032428f94162d32126c5391c1908561ec8527225106ee2f38eac83672a0c51384d115010696082809b02410616860913482f708340dd882b18b2308c2898c3a823f3bdc1c582ff064504763ad91d1057901f604d81f9000201f2085c245070903a602c86fe8167126c961912f191d028600083e0813702841c380b30142026c08e811f03f203a40bd818500c2042a0c2c1d91232227c28e8824821705ec05080e90186026c08e811f03f20ad40d2876b021626920bdc0a100c2028407483bf08d60562074c0e9014201840acc1b3056903a6050811d023e07e40ac81a501d105660bd81b70366069405082af013601140ac80b304ea0a8408e811f03f20ffc02c81850666050432689e121261b1c0a880590862540c33381bd0d8a2d2a0c2c11f07fe04740fc818507fa26920c2c09b03f2005c41c8c6d026204cc350824c82f706dc0d980a1055e026c0228159016609d40fc862b2ab62504326829f030a04fc0a084f9164a2d3c5a48ee1168d0566059959e821703a441c8131104902ce1c080a1813604740fc80010b0a02840598045021605ec02e87b30c7a0df410a8159107211ac27784f9169a504c0d988f4842b18f498881371f11042e050809b0b0a047408f81f9034a075448c875302b2047404d85850166047c0fc81a503aa24640228391051e042c1f2804513a60e42085d27f236502ce0db804502a2028404d8585023a047c0fc80b306ae0d249f68647008a042c0ac93111f8e3b4c7e685390b6e05f4412843082170df43a940b382aa028404d8585023a047c0fc81a503aa246410a8159021602cc4f08e2b0ea616d423585170a1e017428a859100b2114210ac2150136047408f858503f206940ea8919008a05440aa80a1052a0d6c9888fc71da63f347e085b70a72321c9438431279a125214ac0450b8d085602285c70c79028657280a10136047408f858503f206940ea8919008a3e3450485dd16a601640fd849916960854414428f834a026c0fc861f08662d4a050c437008a2b94aad851f01420df49ec822a8143047408f809b0b0a07e405081a503aa246428f81b70002145c2d4850f116e0114aad807315ca11cc0d985b90722169c1ae805d0abe168468c88a106ce0a542f384cf090d028604d8585023a047c2d580b28137000408e811f09260efc48c81a5036606dc0a0815102aa0d6405081f9008a09b4238828f0fca11ac28c952b1326445404d84c515ca18f415a8e49190e16dc988901a89270214050827286cf31741a08c24852b2a1c1a08a7284cb00ac249420d98a630dc9d58c1e8377306c61993ab18890286042840929ee163c08e811f03f20004022863d03760d4c1db90bd21e226940db837d0e1a0b9c4d19071052a02841b389b5156506ee2c780450c7a021412281f900020ffc1fa826502822d644c285d91326012c0d9820d03761b6c7ab45d985be20e472481ba84cb0994042840929ee07e487889a284cb0fd42c78085081253dc32e85d928fe2f84132465d823a047c323c919077d1766000806d0e39175e018803d1c1517461378ed28b831cfc3a541ab8e3e06aa2d9c1d7156916be32a8cbc8a4f196c29345878e76175a114c03d045109c600e8270878f17441e3409d83b20272283c2a10a0d14ae61f81c089e705442ec41e189e607820edc5cf03b50ef61de880289270a9c436449195f612421bac18706e911c64a6827288bb0ea45c341ab9d4606aa217c65f117902760e6809c86470bd41808e6e849f10bc1918255049d116610485190482147c30e8d2e889b11342e087811c890cae4288560864735cc78742d988b2423c0e282d910850aae31990f0853b07c426a85c31a161c0c8d6428f83f253dc3234243812a51720d1c391008a0e3a0cdc0c3017223e40fc81a31ce626920c6c5310cb903767698fcd1f32396c40d85be801f047c00740298b5e16cc2164013919a0be41e74011a1ce140a007c04305420104023802900260044007800d04860e0c03082b5033605540a080dd199227946d5828b09561afc147912b2156063489b945109260fd423289ce831b010408a829d227e0fd4136818d08a10a7602390cf0082010c00884110376) (q (ReplayFast.packedGroup 6 0x11c2d2420d880e1a82104c6c311d507be1398b4c83b720ec68e41cf808e06920d3c6e5072d066e0078948832f03344fa4183850e332a074c6a101d105ee24d89888173150c3488ae5081215bc0bd87a91dba09141a983ff0172060ca5140b9800248a43ce809b066602e20bdc6910a864aa419984090ade10340cb92f91dba18f41a9804502f6203c2e481f314fd065e0fe81cf03d60fd4348854325520ccc204856f10a605ee407817b14fd05e60f981f714a105ae7848b8e828f530473640e5a5ee3a9a071c1f303de28b205fc0cf0bca42dc8d24039807239c2040c4090102098c1c482090a22143c502835b0642115c1998563071a15bc1fa83b9096e02e653f84d903da05ea040c3830a2208ac9ec8ed88007000c02280808007274c60f8a8300062fec62b88e10fce1f6404081f9013602e405f8bdd0dd249f40b595a5189502fe1a8808e817302040018bfb13a62a0c60f80a501722f7406185cc8173026c47087e70fb21fbc3bb81f30dd24c1c0e28c4301c6129c037953e8103000c5fd89d3183e01b456d919b0fce1f6405c808118ad02e60368a8313a6307c0018bfb15b6466c3f587cb0fa61fbc3bb87e70fb21fb443b80bf052e2e6c05c8bdd1e662b6c541806d13a6000c5fd80bf052e2e6c2ed873f0002307c8cd87eb0f961f4c3f787770fce1f643f6887701722f74053881d02de277c4f1836521421a9c38186b10d6a312c20a8179186e2f048e085150a5a1d5a05cc16f0e7607cc19a86e905a649f4a2a8c571896310c39f85db082a02e43158b49186e468c18340bf983e2a0caab8c36810305bc97686e905a244ec5ee400380da274c541800300e6000404080cf186d020660f81f300da017456d91990fde20743bb87eb0fa61f2c39d8667238e03ac054808117ba0cd41068c370fbe32a429683db2222231c12892e51885020603784a913be278c333855922760d44a8b8c5705a205945a48115067e0c147c083090426095c250862f23022e9c416400380ba2b6c1ae8c1f0e762a0c0f986670bce03344fe91c3233233b43f787e70a5a1ddc86280030fe60e943ad400383e633b429680cd0bce1cec19a92a725de35342cd8251044e0894001857c80db01b4072806d01022b745428c5b18a60b643c38b9d06f62ff2036c0bf150a020456e81ed184201b45a5833f07561fbc3bb8584817f02fc62d806d16962a140408add03da308419f83ab0fde20743f3839918a6065c2688c4d0d7e1e540a380ab031e037c5ce831b0bb6069c0cd8c38834f020456e8a8518a613446268147014a01b45a58c21067e1e5424c84cd03da0eac3f7881d0eee212462c81a703b631120a3c1471509065e6108c5300da23145a540bf80da2d2c610833f017e226462940bf81022b7426a8c5280db2a14629808115ba01b45ce80ab017e051e610873d29ea1fbc3bb8146817f02fc62d80e58102065c56e40bf98a6020456e8a8500da0b645ce406d80da308405f838918b502fe0368c2101022b74629837b0f0e2ff2036c06d09020ccc294406d80da31140728c59017e1fbc42481a798a6126c29340e580da3114542808115ba07b400080e50ab22f7c1c1812b17fa0c541d5406d80da02e4072cc5318b602041598adc81730d64253858f1b5901b6542808115ba07b462c8737017e1fbc4248777103a02e40e68c53094a069c62682b309f6316c26686bf0992039403641a7842a314a05ccc59017e1fbc0408add034e314c05c82b318b502e662c87371092314c252881d0eee2a140408add03da085462684fb099a176c072806d001e02e210ac84901020d9c56e41a7826612940428160817f1cdc040943d15b902062d08a8518a607d404084cd0e5e13ec4208843108e1f644408775017e30841c38b9d09ba31341be8bfd0dba46f41538147a5ce30e205fca8518a607d404084cd0e5e13ec42687f1013607e41d480bf18b212a44b5922d066e221a05fca8518a607d404084cd0e5e254427d40818102314c10a8c21008a316c04d837d17fa0e1c5ce8a8503ea507462692e9099e4aec42087d9028e46f2040c21518420e1c5ce80811696083c629804518b61cbc04d837d17fa2a140fa81f9000202940d38fa903aa031c0ff8775108e13f49748499189a034c5ef8d5d1121020610a8c2101360d4c05f8080842b314c39e809b150a011410a8c4d1872507406780a5238d085662d8a8503ea4ba442687f10761076e072806d0889065e0cb83890429065e542819701560e245ce419783fa0dfc5fe8a851872033c1f38c5902de0e6c62981ed00020f1479c81ff024613443b98775189a42fc42386bf032e500493281150932126c0b080a103b631121f3c16f07362a140f680010ab2118c1c48bdf188a2e74095860c842b2e746298a850156136c62684b9217e210c3c4877502e213340fe845f01ce113c24c806f18b20d5c96b81288173314c0008445042a316c4c381f9017205f426284670e31085609986bf12464ddc93289ed039a01fc1f38d0118f612543d4912a80db2a1461c80cf226e04cc0008413083a112c90783db00e6231c24a870b189201b4041829508222b74213858d042901b6adb8467098204cc24a87130e16231c20f91370002346c48c807f00da20242088add084e08567a284d5082a316a072ca851872033c89b813300020f641eb8db50d86) (ReplayFast.packedGroup 6 0x9ba114c7d7052907fe04d816483f70e74148417782ee07fa0dfc0b5174208a42e4417f93a62e120b0ce232699057e88e90f10f2d03ee48a9510815703ec1f9806d015603ec24c806115ca16e4204840b02c2057c0df8549038228f45a48329167d05865268b9b06522e4a0afc0ab087603ec2058409087e10dc24c8ae503f6057c175829682bf10ec572815f03ea07c41758a2682bf16e40368427288a30f414e8ad1280e1aac61a40ab82c205fc572843702be03ec2dc843f0812102c1f981fb01562a4453e85e511fa02d47568a7483f72b947268e4f1cae37ec4c08e5082c305fc02285b914562b9c0b08acb0fbe2b4a0bfc17f02c2011407d849903f6526456641fb81f61024022817f02c22e842e784990b72511455c8ac5144a11ac499834115a905fe0f88ae502be03ec24c85b900da511447e8a7b0646304a0afc06102be03ec24c8b9d14a2011455885b903e25114525415f808a01845588b9d01f612642dc81ed02be51145c9415f80c22e6a07dc15f086e018421f8ae50b7201b407d81fb048a05fc16c856f07ea10341df832f067a2e1466c8306867b17e443e87f110f6212414b85e90e722e8427e849b0a2e2b1c56b90131bce0cf228bd19b015629ca1dfce4f1cb639446fd853b0d510b664868a8715be31545cf82d90156393c7298e5709ae396a0fdc43f15ca04a420686a1121a2a1c56f8b9f169a02ac9528e4d04aa395a07dc06103f62b943af85171b361bb41df824502522c6c03f805908b203ea1dfc061065e01b40af8ae50a620efc5ff4531947a2ccc5a48afd06462a9a28bc0610ebe057c21b81fb15ca274c29881290b9a103477786330a2e1c5c02c85571e3d14c63af8ae5077e3bbc2ab8e8e82bf2b9421d843f02bd12fe00781a488d72b942ea846b0b8d128e4e9858a883f16d420f43258c323bea0ebc657244e14c425181d721561324192418980320fa2087c189097e043a01aced31cb63f3464980350b7e1e847cc876307d610047d393651c5119fe380910a85d3056c05e42e785ce0ba400c9374858b0424162878e8cc72d2c5eb87ef0fda1ddc40e8877167e28f4a4c84992456133403785e525ce461c3da80a50056198c2188aae8cc7022c2678ccd0b3e106a0decb4b037a28745558aa51546246c8cb41bd8cc62cf45218b43037a466a331c66314762cc459b80cf09aa27d2331d19b11821fbc5a08f07147d0b5e1cf80cd05ad197e007899b003a06ba32ec3430af2239c3828dc88bdb07f41a98085217508a60f98a2a807317b411480388ca33a243d78e848c9f04ec0c08de5252e3b549e3418183023e5a326cabf15de297456146479e3601e2000c0010c9d0826000820885570004155464580022412235c00108d5155e00085568c8300043a7463380021ae230fc0010c6502de00080b687e300041f843e380020f8a306c00113d117de0008d268bd7000445845dd800232c22edc0011b21176600089748b8f00044cc45c1800229a2196c001065916de0008d8e8b67000447544f3800213ca119c001046516ae0008c48833f00040cf45a98002327a2d3c001131d169600086c88b4300046974585800223e22bfc0011409159e0008a0e8ab300044e4453d80022712298c0011381149e00089b887ab00041ea44db800225fa26cc00112f913160008970897700044a940278002009a184c39b061112e64618f851e2e3de47bf8e7d1eca331c91d82030a62453a253c03b02361dfc3fd923b21b63f22240d0eb0889118e083838a88bf0f3c05683032185113e19f83411699112e8b091fa886714b40158954883f467c4528d4b24c5101e333910288073d548a642a79eea392c1538f3e835306a422243e7809e03c43a343c58a964aa21dcca3b245628fa1d8c4bb0b8622a21bec54b0d3d0d9e6549181015248d2175c09b0bd5073604d941c837b4654869416195ca23f2096c047017a07e409687612276052c0a7814d03fa073421a83ff0c36108c21b83eb0a9600048428667045a04a41208e09169605842bf83c712ca09d403983370d1228f20b0c2a10a96000427784030d9a06f2096c0bd0296053c0a681f9039a10d400086a1122234442a2858300c2244c02384ef098e1b343b082ea817b10d41b38ae506ae04340aa83ff017a39ac855809b0872011c57281a715e502f61b3810d013610e41f583ff02aa0544023835715ca152c34685510be22bcc05e86410d5e194c1cb40bd8d06000405e83c70e9d04361be84a901420d9c1ab8ae5021a10d41ff840102c204b473590ab074a0f642fb43a5812e10c2096c36706fa12a4200816107d6231c0968d8d0d0601942a590f507fe0a841ac83570666043421a80010cce3e7c0de895f0e4e0e942b381e718f610cca6685b300e6177c32280590e223a946a643a580ca1b321bec10d01ae0d9c1ab806501721a0c05e839686cf12a41b3840102c90d9e1b38047011e15421b3c4a908023ca2086c1cf0219083631286fa821b0b4421a800106ce12a4916837d041a0ccc5728357021a04246ae909f0a32144402e9577122601b400186cd24562e8486e93b10f9a2f4a106c20d02c90df69168d6286cf12a41b3424d8a7a09321b3c40123690d960a68af2851b1a6c15a828d199d0c5621e919e861305bc0e542918c960a42183d4930bf104d609a8e9885671cec3788b8e842b))))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c67380010ade3b9476882d51f2e3a2c2b783bf252e0a8436f861d07860b6c18c8da507823ecc0c584a685b73a2c00082d51a723e5c8a687ff0eca0b6a1e1c2d5077e00047138ef30752328479143c181ee03d47db909f1ee90b567688e8b06063f341be86de822302e46704001881a3a2c2008f9707823f2469c8ed119d20bf494b86df1f0e0a8402480011f6e0b540c5829f1de60e52000c111213200044ad8ef2878301fc04284011d160f041df83c300b23b447cb803b1f7e3f2427687fb10620bdc7ba90cb25823e9428683031f9a21947db91030092199c6cc43c38172339a1e0c15d081e1eda1a3c34703450efe7688e8b05fa3e1a1d0cf9700a60e8436d40d981b23c8a1d4c0511a720e9636d8f96873b15b4242893a87234e64890865b28a10e3e148839686c7026442d434182de33ba19ec0cb01d50cee1668e33219a041c83943159cc241ca0fbc1a5045505ae5c8863102d5075e04c81d683770d640fb41b7839a06fa076c4290629024e60f8c2321f2408a043c1b7214618a444d407d9c3a021c205807c810f10f42148e1d0676102c0439295055a3df419a83cb01563bb41e687f520b238740439295054201fc01f80930b4e07f40a58f4121e60d741c981bb1bdd024e70e8001066a0f2c0e88ed701da04146b840878156021c05d8095012602447608f871c3a148c73e82f71efa0cd40558e1d0a4639f420187f51002106c2558f83138e3d9426980491bdd0cee2068e1c866f02ec66e43359ef2100470e432f8e5615e419787050e06222c33c432f8e5617f443a8873111a220433f4329a1a64eac74e83448623013c02892ce85b7389c768868b1e450aae33694dd105e1282132c0990d4104761148430811b023418880cd023905b60288208823b05bc0b6811c824b049442542098b360224015807910961d7482c884f05b633d20fbc0991a91075e05590ab0a7a3a8209fd08927f21c144f54119958e29cca6691ce81ff055c05e40998dee18e4194873f013207744e983c90cae195443485c50c6e011407f833712d6045488a9085027e046419a8bdd17b627fc55e4119837e29cc5638bd318363074197839d025605c43c2831b019e304a07fc9d3065202641e4873f009201140df863903ba149c32b865510d2171431b862b03ae045488a9085027e03fc60e832f14e62b1ca668bd31836307c0b889f90f0a42fc6d8812b17e20c6c42182ab24be03348ac8293177503fe31c8329013221a41e4873f03ba19540228657015601247c081d70c6e4454842813f0a4e164c1b1811920063f548028ff50a5a03fc30981f71c5a0864abf8fea83ef3e040a580410aa23b8c0fb812d1fd107de30983c1040e344c67987f51fd6213c7088f2e827f131c104804121e1046602281d7210a0ca439f809910d2077432b83c9015601247c0865506c60464001812d21fe07dc0a5861f027e0e0c92f84831b55075e194809910d206ee0248de28233310c62084d115ad026631c863706520cf44e9809900da01cc2ef871b008a18ac36781bf00061ce408c81d717ae06ec6768a270fde1f9c29680cd260a1ddc86280eb04ca0af20ebd49909321ce426684d1233646048e187ef0fce15bc296881d218a281c0eb81b314f6483c905841306760a841c741d78666466c3f390c50fde1ddc3f587cb2302033498289fd0fe61d6c0ca885d0615046631b863900da000c19e84cd13a6026403980ab008a1b3c53994cd182604648c38ca908260f6c0eb87e8867b274c31b8639013201b403985df008a199c367833d037e000c915823902321ce49d38a0322ea473c6099187195214b48fc8599244647ac2e5433d93a601145138ac722462b6a197cc1f183a11d4563432993a601140df83290fb21f9c3f088490d7e01b4001919914e653348ac432993a61afc36086a7008a0cbc19e8328865f2fc460e832f21423ccc5e9433d875201140df86bf0d821a9c199835100da000ca5287ef0fce21243ec83a9037e1ce427d8739067a0cbc5ed84d115790cf6560957517f10cbe332927d15b10ca631c84d90e261cfc25485830d4507de055922b099a012423b81f70e7a2f5c3f7881d0fd61f4c24c804522760cf4268832917f20cbc5ed43298c6e0ca49fd433d95822af4197c33528a90ca6209873f009244ec31b8639083a149c320860d0afe07740398565283e483c2f8806d14f62f6459f806f2a9506a64ec81a881671cd4059432383a21c92183c5ab08d10b663368862858b026c2c242a7894a17b2151c4a907c102062a18080853b026c3d2413984a204e2019c0330b590a5604d840483c305441e140c98a22116202ec2f91c9500462188291066601741ac843109c21d140fc843109ba026ca9f84e1099a0a540978131015610d420890ff28d21f0400881e107020dc4782956d054e0bec672405d89ba026ca9f84cd052a04c4202805d01910a46148809b095207e4050805d06a20114199858b081a32441d284cd09ba0326001889901910a4605c809b01ae02e40fc809b052204c41a6831905461034867809b0316101457680ad1c62378497b93b50a5e430a148c0ab008a0d6c133826305221d1412281f9053a4c440618381056a0b14146429d808a02e405581f901360a841c893bb1de638646ab87d725ee0a8c6f04291817238a47e68f251da614e454d90311176) (ReplayFast.packedGroup 6 0xa6c572815501720d8c91481d504de003c6648c87088a10842d881510282053424684c10696516c16d824500b21bbc0d542db8dde11ec16cc26d15f90a6e14d826e853b4fb41cb429b801e026c875809913a60e5a137c09b029a03f40aa8ae50aa204840ec810715e6094c31e86f7047d094e0a680990d065534242423f888a18f49149585084108568298ec483ab026c57281d502a23d5a0eacae51c9202e494082a100de050410a870b0e261c6c341814d13aa43ac41c80371bd6403c3ff876524520a6c695844503aa0b0445f80590c8e123439142158282053457282a11c9220e448581e70f460e5a106c54b1c6e1a7c1d641ef860600ea0e3c40107fa1a840d0c90d033f07040f7418d86fe1d041a4878e827b2b9476c409d87a21fe483e87ff0ede1fd482c8535085631f496393331a1e0384929403b834204f406b8ed9031a00ec04e815d1035027657280631da63e642df8e5b087a10a429082a104de240404e886b0992157c5a3403b827a068476c8ae51da6035c7cc803b1c52037440d9297276a085201dce8d027a3e6401d81a11f9613b43fa874901ae067c79283f7038d067e76c818d02ae3a3409e8f99007606847e58fc109da1fec41880d710ca432c0cf80c0831b3b6476980d7027a06347cc41a1827a3e6406b8ed91da606840c6c24515ca018c2df8e5b031a4a5a0d0c4091db22b9476980d7027a3e641068e2903424ed447a821584de1af445d420d9f321c847928d130fea1d241fd81c79f823e9c23e82771f71068609e8fc11da63b6406b90cf1f323a3403794df252e1fec22f88310ac61a5422b88650b22067e7d384071f7104f61ff813c831b2b94150826f11760da41a3413d9db22b9421c813c82d3155402889f30af904f601a840110350406a40818081b30fac7d340c18f72035c1ad83b50ad1024657286cf05420ab41c480bb0182024404c8049017248a41ad84c501b217dc9ff80590a96193c0a8815504a503661c680910dde1b9c04c8057071202ec06084c506b60c8406c8049055a2b9436782a100c610e404940d99c664214081814d08f608fa049c13b1bca4f1c2cd8eb71cf20bdc79f40918126024406c845701ad03660498ae52722024c2a2809115ca0ab41c4806307061b3c150810102ae056c2c4835b062a532c06c845102d2117c1e787c71d6d040604880c101760832048c093055a0e341c480c115ca1b3c1508e3302a206940838155204e04049c8854519921514048858900261142080c0812721024e1c68093020204f47199085020605340aa8351128632bc63b413d870604040c080d682030ab45728101059610f463c4101871a024c1c48383014a04f471990850202040c0a6877a827b0d44572806d00e6035c001818d0e7213346788a2714e63494532409388520304156838906b6067c1718383042a056c09e815703d602ec26281a121320c7457282a1087a01cc21c806d04a615bc1fa8ced0126071a129c05908a2330a10ac2ad071202ec060819f06b60e341718365014a01cc036820d00b228f43138b32841b1024206856683430d6c572905d194a17020cfc389018202ec896819f279a06840a8815518f506863dc835a833f44b41ad832104361af40a8814d02aa0e7463d418d841a1cfc1ad418186320b9a06cce7f1cf214dc616409180c6382c76181a11d6d018e01e8ed10002018c713804102aa3e1c17881a51ee900f67df803d1f2e018c2008e26807b018c713840d03023e1c06c8fcd1da200f400080631c4e01047e487b7031a3c8c94b82f100be0a847ba804912920b5404893df0a4506060318e2702a2000206cced10002018c713815105fe3e1a035cd3117c1018e0cf806b1f7e03647c3825300c601bc772855d042a3e941f68ed10002060416a847e842b03647c380630aba3b441d1806f1dca014c1d280d91f0e3b44000821508fd067e0358fbf00de018c768802f1dca3f240cf8fa50aa648e41fe8f96833f01ac1f98fbe80d701bc03180d904e63e1c76883a3005e3b947e480010932255433a89271abe3c8c5a68fa500d640dc9e68eef0cb2197a06cc29d1f7e018c7e4819f1f9a19b400080d91da20e8c0378ee509de3edc2ce82d8833f036414e8fbf04a6018c0378ee500020b6c150819f1c910b6e06c80631da20e8c7e48e7505b30fac7d2419f85b2067c1368ca305b604b431e42db808e0114239419f8a9604b431e921506b648a422887410d76067a16cc4ef20e60d34096845081b3094c0318ed1005e01bc77280011f2e060468982a11c921ffc3b293651f4a03647e682d91e460b6c1b78355063e4f341a7836d21d63f1218fc36f029a0c7a1b6c4cd00020b547ba8e4905423b4420f8e63262a3ebc31d8fb686ab328c1a542db9da200bc0318f971a261ffc3b2806f1dca4d947d282d91e4601ac2b68253030203647e68e49054244340d19033258a20f4120835509010b66031806f1dca0ea47e442d59de64f0206cced11f2e344c3fb874d04a6018c0378ee50302392414e8fbf1f9200041b682d901b10a760aa800084a7018c0378ee504a610e4000818105420a72129c06300de3b94000843903020a840888d5e80c70ffc1fa8fa50742094c7c380011da202e47e682491e460db433b831900c651641a5425384a63b42088c2a1151500061df80011f923b440888e8a8003)) (q (ReplayFast.packedGroup 6 0x233c06a8fb3202a09940e488d121ea1b340eb804900ae0fa430888ee819710e4023408b808e10e404382a1008e02ac035806302ca46d411480d5104638642e88d47011652b429a813b07a61fd47d980cb01ca4bdc6ab856304c60902072c06300da16f41dd853500d609145d187311aae430c0398203276a0bec10f8ebf1172213a065c2a1008e02ac031806b00da16f40438165236a08a406a88231c3217446a3808b295a14d409d83d30fea0eec7d990f506a20d34851889d00ee23bc1cb81eb23ca0b246ab853300e6080c9da805125ee01d406685e7043e3adc736884f04f2180c302860707ce1d1c76480f328ea137c3948414811715bc1d88c3f0215021e023806b0542021c06b82291176428c9db408780d60594023822905420a7402382290542090c035816501721044055806321ea10a421e8cdb06d63ecc99e80951342240406a8333014a1bbc28183e908ee18440369015204e203c6f2824507a61fec418849d023222640d98d650ea2032c347406b854201ac04d80fd249901ae05580470812011c0a98143029e392441c81551196017403182a1201a067c337944d11ea350c87583fd03d1017625480478542022c05584a300d60a840318e4911ea011c0ca805d11960bd4137937d1de611141508bf7010e3b6202ec2a100ba065407280471bd6390c03592cd1c920d4c1a483b500ee217c695850701ae25b41a584771a82079202ec19501ca01ac47a92cd00c6022c3388bab06a60d2442f850704de0bec6f4809b28e601b42e1805d254a2b820cac0e500d623d40318e4901160a840ca808b05420e3a072c0471bd6390c03588f5259a018c04582a1201a19b427687f70e9a0a6c1228059043603940ef835b072e026c35e41df80c601ac47a8e4901160a840cac8cb05ea4eec13740e580c64b340238deb201a01ac47a866d0542390c27687f70e9a0a6c02c86a5048a39240fe80e5119604a417a808304de3bcc81983f1026232e2072c1fd00c64b340238deb201a01ac47a866d1c8613b43fb874d053601643528245069222bc0a880c0808f01ac47a8e49259a018c04582a101ca07f41ff900d038e19b41a98349076a2d3402c80c10f9e158404d80471bd903960358e4901160a841cb93bb0136035a045c06b054202ac03192cd11ea03946f58195040e077c33692810a8a0fbc278808b04de0bec6f484ef0439022e0458194840f02ac02289d30e7e10d437c41df832a01ac022808b0bd257120cac0ab01ca08b46f540e58156018c03588f50a6a392402286cf0542390c1e987fb10de039431a860904de4edc04588fc81cb01ac05588f5259a390c031853507a61fd441083cb0776392402282a10cce19c43368bab250201b42de862d011609bc06b805d2b8a081c0a880fd052e213c7ab849b0a9e4c747648107032a03948868299021e248c28f912081cb0a841b7837f06960d6c651824501c906560a6814119aa05441a690a300ee26c40d19115009a4ffa045c0ab1c9201141508ef3276e0d245fb406b854202ac03580b90116065425180ab00d602e404581950c79076e160853e832b37a403186cf01321bdc024850504de03d40ca8deb094e0bdc71741958d26083415481951d92076c25684231d8d01ae15080ab11960a9416a809b05b60e5c04c82d90a96077c914806a85b30a840558e49054a0b6c0d18371013626c41cb86f701320b6423193311abd0b6e47e93ee85b3131c6d542a5854a02ac4658de902ca0b6c16c806305420b7a16dcde91196018c15082db05bf068c77982f304dd0b6e47e89d3010a452a16cc9d300c60594465900d010a19d45a6801500b10a9696683dd0f890a6e27f85c309ad0176154805c84df3afc1548e4a845b0a8411686d884cb3b241528f4884a709cc1368321088108fe17982fd00923afa0f4c4c30a8104d609a82b483bb0c4419e41d98fce1f643f787770fe644e410491c282db05b415f41d595ca2a2c7248cd9173a15bc1998b8509ea2e4a0e8c2ef05122e8a0b1c1f90136058a0decb4b011e06f40e881d503ae0994266856f0772448c2848b3083ab023c6c581bd167a023c91581d196962cdc5558b5f04ca15bc48141bd811e2d2c39686cf03a22a8c55581bf0cc606f20e8c08f037e2d2c33381d1118228ec598908f108e21dc3ba84d50e5a179406792a10a12374c869951b015213aa0e8c08f037e1b3c3338b4b147e2cdc8cd81d10fde1794aab87df103a0d9c0de41d1954a23045a041ab87124eca088d4c900d902f604581550172054463d808b059a074402182df02aa04442a580bd0bb6015c86641118116026c7198107059a031c8428a8b03562b940888043014a055405c842903d216dc129863d00ae0e2419d835b048a018c835806d142653340d985f5238d06ae21e808b83560fac04d814d0356011c0aa80b902a22bcc2a585f1024203bc05e863d0d9e18fc30b86190c02115427781d515ca018c0ec81dd005608fc7de8ecf1f463ed47d682010116558a11fc23f1d8a3b2c10c8ec883bb38843778d050ca6077211fc52d04ae39d467e85991f35076605c8ae51cae38dc48b8dfb1cea39420d5c1ab017205444e141ab813609bc007829d03aa0554572829b199209bc007809b0282054484280fd01720d8c9148c87088a10840d5823f20e6130c0ec810b09220b620d5c09b01fa) (q (ReplayFast.packedGroup 6 0x2b340788ac48017307c48d80f3037e037c53984fd108642fc5998071017e12a415b802b0156009c05380fd136e26ec5ce8c310f0e13545fa8287022e002c3aa87ff0f6209fc7af8f5d07a2109421a82ec81fb03cc53980a701be06fc01584ab183e246c599802701fa30642f29283288a42242cc89b30aee413a07ecc1f123606fc27e884710ee210c44090bf01be2ccc539807109aa03dc84485150a12178c4d389ab24e6178484081170c5e449a07bcc1f09aa02fc254806f166615bc12c82571f020d4407b903700b503de37a8f0081e7037c052806f00c903c60fa85e5250651142cf89b280cb02fc008c4a9011e019400840e582fa030c26e804681bf29cc60f891b18fe304a05fcc1f184629cc0368b330af2009c06f8ac7017e309426a80e4817f009c5c281f500da2ccc2bc8739015603c424c849b183604cc6098907019e237428480bf00de42e405284cd299a104c1ed937708ca119c222917f092a0f641eb90f526be44aa078c1f50af203c206fc57901bd03c61a1813e81bf2e14061838d184a037c072c5091825037e26684cf039a3072040c081225903562fc83430bfa197438285e10bc6347c33c40d381be0c6c078860a81972bc4a8840c59096013c0298488812b48a487581a5273e0cb2046c631065d022e39c85e7019a0a1411181770eee19d443d819c8113179c3df887b0eb617f410d856f04d5021e2ba820880fb179c4208847109a43143ba88770fe21d6c3f989350bf610cc1d7407b810a07fa035c75b00a20224015808c803f387400ec01d1cfa3b04181803b1d82102c00e840d015601bc19a8027252e016473e824506ee0bdc7b2888f0092058c03e82c6803b102c055801d00de0cd40a58ee708c63fdc68987f51042009c94b809b00823e0431485511fb20f7c98e8fed08ee0fec708842e803b3b0403f814b0136010423181a5071603f42a88103003a01ec00f90eb081a021403783350816199c89d861b192a01aa00fc40b01563224206801f013243ecaad85b30841007e914801f0c7901ee037807c803b102c0378335071603bc02081a508c6021c00e82a1252e01ec7c4408780de0cd468987f51042102c7c0844d0b7e01ec7fc8f7719e64c747f7847707f63844127407b80de0cd468987f51042102c7c082f91fa2181c38384611f9e11dc1fd8e11049501ae02c8f851e2e4cb4726405d804e2e72023c09b142900fe0139296805300a442f4027804e00fc02e40278156018c013807b008e009c47e863c804f018c035803f1bd2392402381fd004e0a840a483b5121620e466a8cff04de0bec47a9229274618f203dc03f00d616e45d58de9060223d2023c027081200fc03582a1008e39241b9813c808f011c15081a306d201ac043941b0116015c2b5807b1ded022e03582a103460da4043837106de00fcab8804d03f202ac1cb88cb1bd208fc47f408784d644c417240478542068c1b78369007e009c24c806b06662b940ad814902ba1d9c0318de904de0bec47a922903b609b4198403f804e126403582a1014a02ac031803f120201b42e184a5095210242058087008e329c1b4837f01ae1bbc06285110116079c47b8253197e016419081c08117009c25282a109320294055806300da170c04380451f6600fc4808429087a011c69584c908de329c1b4837f07e6102425485bd012a10e4035871b1c56022a062c0270932029415080ab00c601b42e18087007e011c653836900d634ac1bf80d70dde12940228fb3120210a421e84c908de0fcc20484a90b7a025421c84db0bba0794045d4570ece01ec25c4047804e126405280ab00c601b42e18087095248a4023408780da30f462b893f1511011e01f8901054210f4023829301561bec3a081a2808f009c25482a1007e01ac66b93290a1e147c1b4863f01ad00fe013803f087a10a402384a5095211b4373863c808f02ac03184391a8e14dc035813b07a61ffc3b280270812051c13280f7094e062c023840b1c31011e0558027007e1024a56806d087a233c21c806b027612a41f993b311a24ddc9b28579032500fe055806b00c6051c21c8d470ba20bec83a87f5087a10a440088cf06063adc75f8ec711da34a41324027808e10e403582a1008e02ac0318087007e1394045801d004e02540a389c705e6031418085d10092554a062c2a1008e02ac0318087007e1394045801d004e02546a3853700d604ec411814707a61fdc3a689c71dae03140658085054213945d18d5705fa481c2068ece8197034c1cb40c5808e021c01f82a109ca022c340801d803a0b147d9408b80d6011c04382a1007e05140ab870f018a011421c808b1202032c7618e7f03de01ac150890b10d217fc67f8de481970a840438157028a022c4858047120200fc272870f004e03bc06281b9008a062c403894f018e01bc055806300d60f2c29b813b07a61ffc3c1811b1cda032c434863c81973a1c19980a51d1a01b436b82f903622a2473d93e111760d24612408b808e021c01f82a109ca05140ab870f004e03bc062818b0156018c03581470116174421c8535042e351a045c2a1008e02ac043803f028a055c38780c500d6018c0a384e5004e03bc022818b0172129c6a380ff0c79021e15080470156018c043806b02ca022c05c94ad0a5a208c70c80cb1a8e220c3fa8749045243d4214843d19b6) (ReplayFast.packedGroup 6 0x214153835301a62ac404d851d224a01ac26687d7008d01ae64386ad0e72179c03581f5011e29140fd88490c4501ae28e81230e72179c2748841109a43142218117019a05dc065819705ae0294102827d00d605d417584dd12ad045e2f78a5281a71ce41a984d502de034c2bd8115121d034e24c9311103d029e042835303fa04c471190a30a3a045424c8027156227dc45a81f10309021e0138b9a80e301cc1c3808713a60dec1538085071202a40538a61019a02cc2f3807115d631845f58c73181607b408b40718712274c1bd8085015229848e98729054e0e1c0388c0917d22ba462f86ad02de07b46fa407193a60dec1c4808501520d4c31880d3179e0ce403840d382e62f72059cbe718e1029e04280a907120a9c1bd89d3070e029c0f880d301d603340598c75181e31945f7811782de0b4c19c88f2816707c40598c0d18c62fb40b786e902560c243f040b389aa07c4318811718062f4419c80b2822f18c40b9881f09362f92075ca9714c62a640b98a6a81a70e1c4e9837b03fa0e2405380850152474c39482a706a6034c54481f10f0e29b45338a5b0672521a069c1f1073e033404488490eee4564a8882850932063c0b381230395029e04280a90c9a029c5448a2f143e05cc51040a983fa045c71140a7a3a61ca415383530112212425a9510810f0e1c150807316960e2408e813d010e287455788e911ca2a7c4e98b4d014e0dec55040a78c9607d42f380cd0e720e7c356844309ce122c26582c30ee21ef42ba85710fc60a1406980ea810f0e2409e811d00e6274c0f88b4b0e72179c1c38b4d02360e1c0538b4b0bce0a84066808709aa423c3c3848719e2065c42085bb0152014403c90c50eba4fcc15e40879696033410181f10e72179c1cf893d1642192c1138225024a210442390c50fb208d43ba8877057a145414280eb010e4c2a092cb4b1b164562053c1f11696179c09f80cd0eb61eec3df90c50fa621243bb88712a22423c14280eb033a19d4335893d12722c8405380a9062e0774092413f96961ce42f3811b9486124c51b864b02362104221837b147104f61a4811d00e62d2c2f3838703fa274c44d83b7169a0dec168870b175246cc10d813d143a2aa43ad918d096504f65a585e703e204f45218b2f16aa03340b7851b096504f60f88b4b0bce135408d8841218a1f643ad92ed147104760398b4b0bce0e1c1cf8aab16be1cb408e834913a6226c5a6837b05a22cac6818ba925da2d443ed8649056104761bd89d31b95046e86e8b4a81f303342f39159274e065c420852d0ae243143ec80d382da4392027c91d0fde1ddc3f587cb0fce0e64aab94470652029c05480d3009e0c1407c884a8233031c76b88a3093201bc07d4117816a428a085c34903fa02ac4b082b501e2050441c40fd9f0202d473e40c98b1e03244e9840b003a03de0de833f001503262b9858f081204a400781f70b1e102407b820b03fe42144e981bd019213e207bc58f081204a400780ab056a056404c8a0d0242274c3b440f3867e0072078c83501ad037e67c858720ae30ba067c24d205102fe5ce87331736235c5cc40b58816055405a8409004e070405f83fd07e6085494b8e9d1c3d02fe20481550382382c1fe83f306d6064476140b5881610240138ecf02aa07041fe92971f29023e5d681f514a501c631e8f8880cb011401385472622026c01d4011889e002e60f800b0932004453981f500ca01b461284cf25d2210442388170eea01c456381f5182632a428490d307b615bc03786f5023901c660f8a73017e004403281f5184a4ba44208833291e114c0389577183501c660f8a7300160044032806d03ea309497488411066523c40b84791952304a032c06d017e009c032817f01ca3072032c011184a307c53980111236002c599802700ca211c3ba8841102e07d48fc8499158e135460e81f51826434c8c38ca90a1201bc2098e1307b615bc85486f5233e2fc2032d08f158d004653980bf002202ac04c873f082a3072008c0bf008a307c0138b85070612aca668bf100da456442087d90c2a49f45e9400b94e6009c5c2800b008a06fc60f8011158e134427b8843217e045c1c188470eea2104419881702e226b45f8806d18260e6c35b84bd28461ce4654844700c9004605f800b008a06fc04c873f183e02ac5998027082a30a45648b89182a1ce4a8891f907061854157884117e60d045ea8e130fb20d82005c011183e002c1d380bf09c612a47dd4065a5ce31fc2848ca9082e02a41de401194e601b460f9511108e1dd405f80270022029406192e71705004603280c7011e0784008406581f601bc008400b94e6037c60f8071001601bc0328acd02ee033c5624065817e0194254822880e3002c60f8071186229e40bb80cf183101c660f800b14e6135448d8497038a463a005c0df183e246c0058071016a03c460f8b33001603cc03888b51082205c86280df123602fc07b87871776305c5fa84a924164764365818706ea09d41ed827706f103de5998c1f116a135405a91f9176e03dc28440f3923630c453c8bbd20325442038c0df0016029460f891b00e2288c26e81b701e329dc52b85e7183e2ccc27e94a91082094464b8a7080e3037c005802b0956307c599802700da246c0fa84fd23f203c45db400b983e246c07980df14e600ac25580270016)))) (q (q (ReplayFast.packedGroup 6 0x2d40ea8dc680fb02d428c801f06a643e40ea8c4e80d724641a540498006026c00180b5003e012402f8003003249e41b487ab004e02d4055801f048a01ac794902f0e1a33ac8e9934d1e0501ae02f801f04d208c4001801924f202ac1bd8383066e066a02fc0030136000c00c805f28b20c8c1a5405f80060064a2c8b1f0f5602d400f806b134606b402f406b8a3208f40748067819201da02fc00300322c7c28c801f1e8e09a200cc0030136017c00c8319000602f405a80ab003e12fc85181a3276e0b840ea854d1155017e001809b0032000c05a801f029a428c02f81a30646326a02fc4bf0005006600c8003016a007c024c4bf0251006600f834d04d208bc1228003034a003c01240038006012431e800300ce02e402f861d003e0d44a32862518de0064a34886880cf017c03340698a8603248964067803e059202fc00300924eca001c01f00d201ac76c833315ca009c6f09297048a017c669845706320604865906928b222bc208806701b61f9421e842901da44b40d483b32156000c00586cd113101ae00f8ed9004e378405681ef252e12bc86182450d3219f2034c01f00723b646f08027252e09140138ae505a2007c03181ef007602b471a809d218639e41b4818080bf017c0f790c280bf007c056405785821d9a026c6930132250200fc40100ae054400f403d9ace16fcae2401f809a01bc00f82f1004e00f494b8f6680af0134013803d1db50136026804103490136013803d252e102c05580630a72009c01e813b20521e843fe805d00ae1e64824805f255202140238457056e0fdc026405f81723e5430e80270a7200f4814879b0e9a199c1a89223112e51946378f8b0a9e062202bc027007a4a5c02b405d82760f4c6f0405b9bc60bc417e8e7a80af01bc19a82fd1cfd01367c593831e3100f601e824500ae03cc005403d809e00f402e805b00ae055c0a2824529ce017c4a1815102ba019406b804d03ce07843e78c81245a35448d8406595ca0402026cae501ae144c0f388d906e201344348d5080bb017c122805b091e015c9b9805d058226c44a7405b82a22b94199824500ae002c0138401007a01bc1308b9d00c601949d287eb0f5a013c10d825f0ade016c1cb86cf0092024a02dc05f128605440ab8065018235dc1cb405783fa091403789d300d2095402d801f02a20d2402b80c080d310344e9805900d205441a48d8700af015c6714069848a00f402c806900fe020c4e9820f03fa02ac03788fd06ee0edc00f809b0e160bfc7958395035e3f2c189809f012901a60fe80ab070e0dec15a806906ee13ccaa082c103c5013e2068058807b013c037801f048a103402c803d053e0176022815702a201944e9834900b90196022858b00c900f6122804f00de007c2068059007a01a60ab815113a60d241c4805d99c63544060403d848a013c061843d001601bc00f815100a21fbc3bb840102761004572840b007a05140ab807f004e02940378091055a0e4c30f842901da039c3bd81b5056e3d347c9867b1f5501461d593a501c5013e122840d04aa091c7908333067e00540054047804a011c0398b4b0016013c028801100ba01a44998b4880d328fc22d80e517c5017600881f9013601840058b4b09320a54050806f010600742ac894f018e28f439d92a7236e4f82028c051009e011c5a6807300ba28f40df8b4b00161cec045807d0249017602381bf00a200940308063169a002c5a5802700e6017451f4051808e26ba027c047004a009c0398045147a06fc03080631696002c5a6804f124a24a40288aa680bb24b44978aab00a3033439d8ced29ea19d42968571254e3304977805103b1013e0668045037e1b3c5a5800b0e765264496892f15562d041c181d316564bbc0b7804e804b009c57e80250376009402e806b004e12646438085010e3414051870b0e261c6c32d80d7242a01a42084087810a021a044ca4d170a0d145c9406b804e0214035808787ea11c2035cc87093202ac68295b30e161c6c1c884ef082a2864208405d808e01740138085004a0114558807300d60d341598b9b00f62932035ca4d00d60ccc5cd8933170901ae06682b300f62e2c5d68fe116ea330432592330a490096023805d004e01cc0358025010d01ee03d9510804b02141f281f90546026c0b08025172229545d78bb1174a126c499402587ca00945248a5114a6070c527402581be0f9404494f5004a2e6a044cc1f171e07d40b54087808e0e5a03dc849011101ae02e802700e6002c51981f3161204dc44380251605011e0388047004e2bf2023d4f313a601c402e8071010e01c4023835d054e0d4c039806b004e023c24c807b156213540538a530936293a053c5e7019a121c0cb8cf122b216ec0158841218a0afc15e805122024e2403c408f86ba01cc0388a4d019a07d4a888177019603ec78e88410b36440401590c50f6232dc15f406b854e009c1ae8ba51762295424d80cd03ea47840bb80cb1e3a14b42cd8cdf2201011e03985e7054e01c41cf80870e72011c0358027174a259c5d8896914aa192424d80cd03ea12cc0bb80cb01f6210413d802b046a03141af8127063501ae6088b8114de05ec602404780e601c404387390bce0a9c1cf8047004e25145be8947148e2dfc24d84b3019a07d40bb864910823c7411a86d301f1011e0398027014e) (q (ReplayFast.packedGroup 6 0x8c023801f002602d4794809b0252003c08a8003056a0a241458ab70bb6168458b845101f90066009800300b5004e0118019004e00a45ce8063006600d41ff856f017a0ccc0018a8b042257140098d6707a21fd43ff90590ede00f401f800b076a0ecc01180030136274c44d885f065632bc15b8d2b050600847a9403fa302006c0f980b0807b0ffc0018d67003e01541e887f50e920eec29c8027040217942f085e3174e4f1c98d862f07ea3e9a01ac0bd0006007c58382f9103500ce01480bd00660ffc0214033805202f40218029017a008c0968b4d004e02d403185390006007c0198055096e044c73a80d8805300a40138003003e00f41c286b30f4210e43fe8086805300d4013801f1bee0064031853920521e843fe8003007a0e1406b900f1bca108c2a5802913a60ff41f5922909b6341440740298006008c06b8027003e37dc29c90290f421d8c1c2803d26ca1e644008a33173a0ccc005807f068a0bdc106932f1ed5006600c803f017a000c00f806300aa095c01980130052030c02485630006008c44d80568093008c04882ad0186000c199800b072601441ae8ccb0fce1fb48628877017a000c00f805504ae00cc00980c300be0d44024405f8ac6008c02bd08504810126011800b018602f41088003003e015412b803307fe359c10983d30fea416412480270b0e015c03980491b5e10a421e877d1129015e011885f0016161c05d80a5017a0ccc0138003056e0b3421080c714be10f411182811802272a024d0ad00e500a602483570051004e001801f002500a6024803f016a008c05e80190006007c02a8257006601dc1bd83b3070e0e2415a80292b8a08441ff8d6704260f4c3fc907d00c60ccc01381411136042c41c805701d602cc280864d1a8a03843c384d50b2e112c60640578422000c00f805504ae00cc1ff8d67042612dc1e987ff00c6009cae282b50ff620c43b787f51002017c02b84cd084a3a6c99793630a12128202fc2110006007c02a825700660ffc6b3821307a61fe483e8063004e33e402f84cd084a02348f18e9a80bf000c108801f00aa095c01983ff1ace084c25b83d30ff241f43fa88210776018c01195c91b5612ac02f8f77079e34741608caf1f72078c087405f804e000c10082f90c5a219c3348d53174e1a5a02bc00314225722024c2b504ea00fc05e80032b8a0064108801f00aa095c01983ff1ace084c1e987f920fa1ffc3b782490666009c011800b00ae0e04143805100e61f9c02482b880af008c00580bd0066018c199802705220e4c36785010b9606fc2ca801a807f006401ac0570172000c00f803d160e095c37040198032017c00c802700063b6a00cc439003202f405a8023025a2d341ff8003096e044c01a4019803e006402b84350a9600fc218806507124fba032c2b505160a24143802300061b9404c86e70dde0d6c11988150b5100fe2a582b50516008c00182e91a1206ac11983250dde1f4403e4019803e37dc15a827507fe008c199800300e60e8c21a8423007e10c4407801900160e244e9889b06f618441474019804e40a43d0876d0f3220040118b4b0bce007c95380510fce431415e82bb2416012406888a7003100fe21a8a168047007c0118273048a0ffc017c03f00063d9c1788f788047008c122802f00bf02f4021c0270006418a011c023007b000c06b80b912bd00be01183ff005e02f4019c00312b900be1ff80230006257a011c353003e15bc1368027048a000c032803300be02f401e850b151602ec0218199013615bc57280bd0a9a009c001802f0d661e843b187fd201e4d9469b86a50ada0fa449d8429029a12ec0818023060e1dec1e38392807b017c05e803315ca0914001803d00c5017e0198027048a017a043d00f1bc900ce21c8033010e0be405e8ae5048a00d2043c03309de02f40328ae5010e000c00f8054810f009c359879f10de000c7bb856f00c6286c7b781130892174a019c439048a007c0138df70c1e1e840438003086a00ca043c2f700ff15bc5728027003e0fac3424033804e392c73d80331ee1019612283fd004e02d402fc01f0072183c3d087fd00063794807907e80af035c001c05700060ffc02f89d3078a071a02fc00306fa000c0e7805700be0ecc1da802700060ffc00f80ad1b0e1acc3d083490ec615a43458e3080bf015c00183ff003e32ea02bc0030872000c1be800307fe071c00181cf00be015c013800307fe007c0568d8703de217412b86511c622d3403282070b15017e5728057004e000c1ff801f016a01f46fb852b019e1e64824830d00060ffc00f80ad1b0e442435e40578006017c1be843900ad017e0e7800280af000c1ff801f04e609b418c8ae5048a009c6fb80cf0f32416403f800307fe007c139826d06322b94a4080571942180414682b50582009c1228df7019e1e7c437824d00be1b3c0f78e8d0ca218d202bc02700060ffc00f827315ca09146fb80cf0f324164136831900ae01fe0d1806b06ba018c0f78e79258e38d202bc31928b22b941468057056901f6174835a80d70da45fb405f872607e40844049819a034405740199c0210646ff400d80da06fc22e89371ced000e001809b0092017c001801924f20da458f862128b2427c3d580270156041400f806b001a010c007807d0b020b2c03f837f13a601dc98880dc80ff) (ReplayFast.packedGroup 6 0xd2407840158002103400a809b002a003c000811501720ccc1ff856f00c2008c333858f0036002c04a8063012601f402d85df00a2175ca6e87eb0fce1fb43fa87ad0f9621dc3e180650c12451436786d50da20e4c11a835d0052022c18782dd01de0482014c8131695008e000802304c609141ff80610172005a011c01500020ffc03080b9130a0454199800b004600a40238063012601f402d805100860eec2eb8fe500ea1fac3f38203043e1fd406687cb218a0194304884f0b2a166c15e4029804600540a0835b001e02d406184bf0bb24bac38d80bb0166041c069808e8047002c19980010ade086c011804700a2534c0454023802a0004040839306b619f4005800f00c2036401480d5014a17ac1a580c70d9a01b49828238803716242c1868707aa10b42d28392802b00541488000802b018400083ff017200541228263002f2614049807d1ff6010a00ac333002a002c02887ed10ee000434c866701720ffc0308985011e035c02e87fb1062128439e83510ade189421685df0bfa01b200ac35b0016000405c833307fe15bc030801507f200ec031809300fa3aa429a80390d7a0f4c03680530ab601d43fa93ab1919005600080b907fe01844c2835b037e01dc42f800b0666035c35e87b908ba024c03e8075002a1fbc06d8777014a44e200ac333001615bc8da809d0bbe006c0364001802e026c00089d3004600d400e800103fa0e2404283b706f61c2c00a805923662d3458e8327155a0ce43c38b14806b005c0a880238002008c1ab8273002e02d401180010e860d5c87d85af240a005c05a800103fa057c01b4023804609cc0118035006f005c05a800103fa3ca48518167025e003c02c864500e201ca01ac023002e02d400081fd071243c485187971aa20682011c00106a6005c00780bd00020d241c49085156e008c02c950300b5008e00b80b500c222bc3e788e2802f005c1bb8000802f00041a9800106f60d5c1c4863d0076035ca81818100b1004e0fe80a1236a184406e400780b24c8c02140039dbe0222000c003095200040348007010a03da003c4a9038209cc0de40018002000c09684a906b2054405e80130132024c03e805b0086175c09c94dc8003000c254896b001600042b980f3037900060018351066625ac0058061000212a43338099011e14b4003806f01fe04ec04983d30ff61fdc418874d094240943f587ad0012016482380428013086c81b808d264200fa003c00300c2000404c852d095202241a8896b0cce01f400290370822043421a81f9010e075c36680070146357402b843911aa005c15a80a710d1001e21c80d0800b026402c81690085000e001833328360042001c0690006001400383f307fa008a003c085048a026c0fc818b00c2028404b8df700c6026403e80890a5a001c0068092800b002c002840b07fa018477683f3093202643ca811100410016005806100d2000c02280df013607e4050829500de100404181451dda0f8c063818b00c20a84031809301124bbc10b800901de48fc05b80488007000c042824500c200141f983fd1dda0082011c0611dda0214122802180fa00fc3548092800b000c002806100c6021415082ad00aa10a421c803518f6024c05885d70cf500160018061056a021412282a100c60264024808f00fa14b4015800d0822024c05880d10db61b3c00284d70962016c05e80c5019d003604783eb007e4d3c9b2805b0eba01341be8821015d000e0068003004210f403780a5001602442c383930c3e03b44a780c727c206d40434021837e002c1568091087a008c2c38393075e03b43f587ed111a21dc03082a100c6024c02a80870776175c1028c691b16008454e4003801a01840df800b054200dc037815108023bb475c806300920144049808907a21fbc4b187ff0eee021c3b78425006a000c8699362806f01840058023006e045405e805f80c602640248051011e024c03e805b0fd60f44155866d0f961fec44c806510de182422440378822018415a835b054200dc776806301320124049807d01120f444b18139010e1af4021957b0189008e1ad800b07d627bc028808f007e03843f5811509de1f2c032805f00460b44089899481c30d6c047803f08a201f4044808f013201642958319009a01fc01180f50c26086206ed469115e027402c804680e30adc0384047856e011a012c2b7004901ce0e8807281b70adc09a40d9834e01ca06ac18300e5000e001871481a7000c38840d18dca01ca067c0031c5d032e00185a2818b088403940c385de01ca060d07100e502ee47d80728167390403940b1856e11c2057c0031de902b615b8d22814f0adcacb40a3856e4b8a04fd25700e5027616780728133000c7674095800633ea049c0031d85023e0018eca811b000c12d408b80060972044c0031cd9021e0018ecc80ff000c75f407d8006382a034c0031d810196001830480bf000c185405b80063b4a02bc2b7047501560018eb68093000c71b404380063a9a01fc0031d8900f63218072806b000c7634033a05e01ca017c22f00e500a611b80728047000c764400d801612643ca800c804315e406a400d801600345a4401f87b602245ce40199cca2e72009c12d06a23d62001c0ab0026008c001801f0032070427c80690455006600c8013005d0066009801907fe071c2a5812d0872))) (q (ReplayFast.packedGroup 5 0x1e013800113a6474c3a080070012023c005803109360a9c01b400b80da000401391d3000e0024047800b0136015408a872906a6274c26a890f038a27d403790bd0085002e00083530af50026000802706a6274c00b800900360ce4034400980020214054400780da00048e987410e1a1ca41a98499016a001c03d8119013e00cc03593b3023d001e0008027016a274c01a80170c624ecc01d400580620d0c01e4003802e0d0c00e4001801a009c026806900060d6c00f808f008600042f94003801a009c0268069000a02e4148804700ca1b0457290ab099a000a002c099000a00340138018800b0034003807d004e01340348ae500c60264296866706a2002404484a9000a40dc208843503ae01c2004c00d004e01340348ae50016045402e80b5017a026c096805e800f00340138059009a02640058067294a1fac3d68019001a009c026806902a201bc5728063013214b433380ff06a2024c09d83d30fee1d340048006801b091401280850022007c012833306b20214047809900fa009c122800d00ba02f4024805b005619b49a7800e801b007c042809900fa0914044802d001a009404282450666009c0008020804b009c12280850a5201a4134803f004a00ba008c263002100861b58020803f009c24c80528003000400f401980020062035c00100d50096000802480eb00041ca4073800202fa038c0010b15019e000817880cb00040d1406180020a7a02ec001151501660008b9c80af0004988405580022ac2029c0010fa901460008f2a809b000409b404b800204a2023c001072d010e0008c86807f00049a6403d80022c2201cc001149900de0008ba4806b00045d7403180022ec2014c00116fd008e0008b76803b0004581401b80022dd200bc001175900560008b9a802302e41ff8ae5002d003e0008b9d14a62e3c1a28b9480073c14000c001081a003c000801501921984001400f8022005413480230006004400780b5002a00048e980ad007a1912008c023016a000c00a800100ce00448518b1e802300541154003802a000c00e80010192021400840038002005406483ff00c2000c204854326624aa4047806300fa024c29b88830fea20841fa80ae8007000c000801507fe02d4034807d0126016c04780310ce253743ff87fb0eca20c424f8477003609149b28079007e012c339400380020054064801b0b1a008c954800300d1008e00a8ed88037000400a80c9002201a200ac01513a60004011826700ee005405c81510035008e00a89d30046003c0d280b5002a00041ff8387210a04841a48353115e041c047807f07ea032a011c001002a0d4c05c80770037) (q (ReplayFast.packedGroup 3 0x1d041bf927900fe002420a80728013009c01182d30051001e0008027000a000c05e805b13a6015a002c0270002001c005800306660d2400481f5000a0034022805513a6003c05c86f7019e018421c8012801f009c000800b011e001c0018333069200240fa8005001a274c06b8043031a04cc308871b101900360368027000207f44e98031007a15e441580370c2222b4027400580021b3c4e993ed004e1b3c0064003804e0004036800b000e07f44e988fd076e012c385870d00de0ddc04d804100d2015403a8003000a014426a831304e2065c060400d80ae00ea005c001004e001c20489d300320262004c0270029) (ReplayFast.packedGroup 0 0x401380388003000401380ab13a6000c1a48005022a02f404d8055000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35973 : (runProg 6 (evenMask 217) (s35973,get4 s35973 0) p35973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h76 h82 h88 h90 h94 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7681,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4696 u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5692 u42 42) u106 106),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2912,Z6729,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z181 76),Z3841,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1045,(R (R (R Z4884 u42 42) u72 72) u106 106),Z1045,Z1045⟩,⟨Z2198,Z5950,Z2198,Z2198⟩,⟨Z3100,(R (R Z7086 u24 24) u88 88),Z3100,Z3100⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4164 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1304 26),Z5203,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u49 Z2510 49),(R Z6182 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),(R Z7283 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4446,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1534 94),Z5362,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2673 u36 36),(R (R Z6394 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3418,(R (R Z7507 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,Z7850,(R u65 Z30 65)⟩,⟨Z925,(R Z4756 u72 72),Z925,Z925⟩,⟨(R Z1923 u103 103),(R (R (R Z5735 u42 42) u106 106) u120 120),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2953 113),(R (R Z6801 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1076,Z5061,Z1076,Z1076⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),Z6000,(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨Z3121,Z7164,Z3121,Z3121⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4222 u103 103),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1376,Z5246,Z1376,Z1376⟩,⟨(R u113 Z2535 113),(R Z6230 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3260 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4508,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5402 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2719 49),Z6448,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3495,(R (R Z7535 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z967,(R Z4782 u72 72),Z967,Z967⟩,⟨(R u102 Z1968 102),(R (R Z5838 u42 42) u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6914 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3984 u72 72),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1167,(R (R Z5131 u42 42) u106 106),Z1167,Z1167⟩,⟨Z2339,Z6056,Z2339,Z2339⟩,⟨(R u127 Z3154 127),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4262,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u26 Z1407 26),(R (R Z5288 u103 103) u112 112),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2568 113),Z6300,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3294 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4624 u42 42) u103 103) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5484 u103 103) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2766,Z6548,Z2766,Z2766⟩,⟨Z3543,(R (R Z7560 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3808,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,(R (R Z4834 u72 72) u112 112),Z1004,Z1004⟩,⟨(R Z2107 u42 42),(R Z5859 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3062 127),Z6978,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z364,(R Z4044 u72 72),Z364,Z364⟩,⟨Z1274,(R (R Z5177 u42 42) u106 106),Z1274,Z1274⟩,⟨(R u102 Z2394 102),Z6122,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3203 u30 30),(R Z7233 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4304 u120 120),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1468 u30 30),(R Z5310 u120 120),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2623 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3353,Z7482,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4658 u42 42) u106 106) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R (R Z5636 u42 42) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2808 63),Z6624,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3595,Z7625,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7685,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4708,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5703 u112 112),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u49 Z2921 49),(R Z6748 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3858,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1052,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1052,Z1052⟩,⟨Z2214,(R Z5964 u82 82),Z2214,Z2214⟩,⟨Z3108,(R (R Z7092 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z446 65),(R Z4174 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u26 Z1311 26) u30 30),Z5207,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u49 Z2520 49),(R Z6194 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3248 127),(R Z7288 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z669,(R Z4460 u120 120),Z669,Z669⟩,⟨(R u94 Z1541 94),Z5368,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u100 Z2687 100),Z6402,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3455,(R (R Z7511 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3706,Z35,Z35⟩,⟨Z940,(R Z4763 u72 72),Z940,Z940⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5744 u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2961,(R (R Z6805 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z258,Z3881,Z258,Z258⟩,⟨Z1095,Z5067,Z1095,Z1095⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6022,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u63 Z3125 63),(R Z7175 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4227 u42 42) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1388,Z5253,Z1388,Z1388⟩,⟨(R u113 Z2540 113),Z6244,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3264,Z7331,Z3264,Z3264⟩⟩,⟨⟨(R u94 Z707 94),(R Z4522 u103 103),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1606,Z5410,Z1606,Z1606⟩,⟨(R u113 Z2732 113),Z6464,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3505,(R (R Z7541 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3762,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z973,(R Z4788 u72 72),Z973,Z973⟩,⟨Z1990,(R (R Z5842 u42 42) u106 106),Z1990,Z1990⟩,⟨(R u63 Z3024 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4006 u72 72),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1176 u88 88),Z5143,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2345,Z6080,Z2345,Z2345⟩,⟨(R u127 Z3165 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z601 76),Z4268,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5294 u42 42) u106 106) u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2573 113),Z6320,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3318,(R (R Z7405 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4638 u103 103) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5491 u42 42) u106 106) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2777 u38 38),Z6566,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3564,(R (R Z7564 u24 24) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3814,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4845 u72 72) u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2125,(R Z5864 u112 112),Z2125,Z2125⟩,⟨Z3074,Z7033,Z3074,Z3074⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4123,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1283 u90 90),(R Z5188 u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6148,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3212 94),(R Z7237 u82 82),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u76 Z617 76),Z4311,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u94 Z1478 94),Z5316,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2634 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3373,(R (R Z7492 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1817 u103 103),(R Z5648 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2820 63),Z6668,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3615,Z7648,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,Z7743,(R u65 Z21 65)⟩,⟨(R u26 Z878 26),(R Z4718 u112 112),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u100 Z1868 100),Z5707,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2930 49),(R Z6761 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3862,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1063,Z1063⟩,⟨Z2237,(R (R Z5976 u24 24) u88 88),Z2237,Z2237⟩,⟨Z3112,Z7113,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z452 65),Z4184,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1361,(R Z5218 u112 112),Z1361,Z1361⟩,⟨(R u113 Z2527 113),(R Z6204 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3252 127),(R Z7292 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z682,(R Z4484 u103 103),Z682,Z682⟩,⟨(R u94 (R Z1548 u90 90) 94),Z5372,(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R Z2695 u120 120),Z6416,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3463,(R (R Z7526 u24 24) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3729,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z949,(R Z4767 u72 72),Z949,Z949⟩,⟨(R u102 Z1959 102),(R Z5751 u120 120),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u26 Z2978 26),Z6847,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z271 u38 38),Z3886,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1112,(R (R Z5081 u42 42) u106 106),Z1112,Z1112⟩,⟨Z2302,(R Z6034 u82 82),Z2302,Z2302⟩,⟨(R u63 Z3137 63),(R Z7185 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4240 u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1393,(R Z5260 u103 103),Z1393,Z1393⟩,⟨(R u49 Z2544 49),Z6264,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3268 63),Z7340,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4528 u42 42) u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5417,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2743 113),Z6477,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R (R Z7545 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3769,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,(R (R Z4795 u72 72) u112 112),Z980,Z980⟩,⟨Z2003,(R (R Z5846 u42 42) u106 106),Z2003,Z2003⟩,⟨(R u63 Z3037 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z4024 u42 42) u72 72) u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1235,(R (R (R Z5165 u42 42) u103 103) u106 106),Z1235,Z1235⟩,⟨Z2352,Z6100,Z2352,Z2352⟩,⟨Z3182,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4288 u42 42) u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u76 Z1430 76),(R Z5299 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2596 49),Z6348,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3322,(R (R Z7409 u24 24) u88 88),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z744 79),(R Z4648 u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5595 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2788,Z6584,Z2788,Z2788⟩,⟨Z3574,Z7572,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z147,Z3826,Z147,Z147⟩,⟨(R Z1021 u88 88),(R (R Z4851 u72 72) u103 103),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2133 u106 106),(R (R Z5870 u112 112) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,(R Z7043 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z408 1),Z4138,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u26 Z1290 26),Z5192,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6166,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3218 94),(R Z7256 u82 82),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4342 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1482 94),(R Z5344 u103 103),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2652,(R (R Z6383 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3392,(R (R Z7497 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4672 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1848 100),(R (R Z5656 u42 42) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6688,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3619,Z7662,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3682,Z7811,(R u65 Z25 65)⟩,⟨Z887,(R Z4728 u120 120),Z887,Z887⟩,⟨(R Z1894 u38 38),(R Z5731 u103 103),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3871,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1071,(R (R Z4902 u72 72) u120 120),Z1071,Z1071⟩,⟨Z2242,Z5984,Z2242,Z2242⟩,⟨Z3117,Z7147,Z3117,Z3117⟩⟩,⟨⟨(R u26 Z476 26),Z4192,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1369,(R (R Z5240 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u113 Z2531 113),(R Z6218 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3256 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,(R Z4498 u112 112),Z693,Z693⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5398 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),Z6436,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,(R (R Z7530 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z961,(R Z4772 u72 72),Z961,Z961⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R (R (R Z5820 u42 42) u103 103) u106 106) u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3002,(R Z6904 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u102 Z282 102),(R Z3959 u112 112),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1150 u24 24),(R Z5094 u103 103),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2313,(R (R Z6046 u24 24) u88 88),Z2313,Z2313⟩,⟨Z3149,(R Z7196 u82 82),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z555 79),Z4249,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u26 Z1398 26),(R Z5265 u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2548 49),Z6288,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3272 63),Z7394,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4542 u120 120),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1659,(R (R Z5457 u42 42) u106 106),Z1659,Z1659⟩,⟨Z2753,Z6492,Z2753,Z2753⟩,⟨Z3538,(R (R Z7556 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,(R (R (R Z4806 u42 42) u72 72) u106 106),Z990,Z990⟩,⟨Z2099,(R (R (R Z5850 u42 42) u106 106) u120 120),Z2099,Z2099⟩,⟨(R u127 Z3051 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4034 u72 72) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1241 26),(R (R Z5173 u42 42) u106 106),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6114 u24 24) u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R Z3199 u30 30),(R Z7221 u82 82),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u76 Z609 76),Z4296,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u76 Z1440 76),Z5306,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2609 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3327,Z7429,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4653 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R (R Z5625 u42 42) u103 103) u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u102 Z2798 102),Z6600,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3589,Z7576,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3830,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1026,(R Z4858 u72 72),Z1026,Z1026⟩,⟨Z2191,Z5902,Z2191,Z2191⟩,⟨Z3093,(R (R Z7068 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z420 1),Z4146,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u26 Z1297 26),Z5197,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2477,(R Z6176 u82 82),Z2477,Z2477⟩,⟨(R u94 Z3223 94),(R Z7267 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4360 u120 120),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1499,Z5352,Z1499,Z1499⟩,⟨Z2665,(R (R Z6389 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3399,(R (R Z7502 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4684 u120 120),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1852 100),(R (R Z5688 u42 42) u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6714 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3635,Z7677,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7682,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4698 u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1858 100),(R Z5695 u120 120),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2914 49),(R Z6731 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3847,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1046,(R (R (R (R Z4885 u42 42) u72 72) u106 106) u112 112),Z1046,Z1046⟩,⟨Z2203,Z5954,Z2203,Z2203⟩,⟨Z3101,(R (R Z7089 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z437 65),Z4168,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1308 26),(R Z5204 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2514 49),(R Z6184 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),(R Z7284 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4454 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1535 94),(R Z5365 u103 103),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u100 Z2681 100),(R (R Z6396 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3420,(R (R Z7508 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3701,Z7852,(R u65 Z31 65)⟩,⟨Z926,(R Z4757 u72 72),Z926,Z926⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5736 u42 42) u106 106),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z244,Z3878,Z244,Z244⟩,⟨Z1082,Z5062,Z1082,Z1082⟩,⟨(R u100 Z2276 100),Z6008,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3122,Z7166,Z3122,Z3122⟩⟩,⟨⟨Z512,(R Z4224 u103 103),Z512,Z512⟩,⟨Z1381,Z5247,Z1381,Z1381⟩,⟨(R u113 Z2536 113),(R Z6232 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3261 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z702,Z4510,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5405 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2724,Z6454,Z2724,Z2724⟩,⟨Z3496,(R (R Z7536 u24 24) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z969,(R Z4783 u72 72),Z969,Z969⟩,⟨(R u102 Z1969 102),(R (R (R Z5839 u42 42) u106 106) u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6915 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z293 102),(R Z3986 u72 72),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1168,(R Z5135 u120 120),Z1168,Z1168⟩,⟨Z2342,Z6064,Z2342,Z2342⟩,⟨(R u127 Z3162 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4264,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u26 Z1409 26),(R Z5291 u103 103),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2569 113),Z6302,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3297 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4632 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5488 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2768,Z6552,Z2768,Z2768⟩,⟨Z3553,(R (R Z7561 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R (R Z4835 u72 72) u120 120),Z1005,Z1005⟩,⟨(R Z2108 u42 42),(R Z5860 u120 120),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3063 127),Z6981,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4046 u72 72),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1277,(R Z5184 u120 120),Z1277,Z1277⟩,⟨(R (R Z2397 u106 106) u112 112),Z6124,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3208,(R Z7234 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z614 76),Z4306,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1469 u30 30),Z5312,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2624 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,Z7485,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4659 u42 42) u106 106) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),(R (R Z5637 u42 42) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2811 63),Z6628,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3596,Z7626,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,Z7686,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4710 u112 112) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z5704 u112 112),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u49 Z2926 49),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3859,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1053,(R (R Z4894 u72 72) u112 112),Z1053,Z1053⟩,⟨Z2218,Z5968,Z2218,Z2218⟩,⟨Z3109,(R (R Z7093 u24 24) u88 88),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z447 65),(R Z4176 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u26 Z1314 26) u30 30),Z5211,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u49 Z2524 49),(R Z6196 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3249 127),(R Z7289 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z671,Z4466,Z671,Z671⟩,⟨(R u94 Z1542 94),(R Z5369 u112 112),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2688,Z6404,Z2688,Z2688⟩,⟨Z3456,(R (R Z7522 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R (R Z4764 u72 72) u112 112),Z941,Z941⟩,⟨(R u102 Z1956 102),Z5746,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2965,Z6808,Z2965,Z2965⟩⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z5069 u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2295,Z6024,Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z7176 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4228 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1389,(R Z5254 u112 112),Z1389,Z1389⟩,⟨Z2541,Z6248,Z2541,Z2541⟩,⟨(R u63 Z3265 63),Z7334,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z708,(R Z4523 u103 103),Z708,Z708⟩,⟨(R (R Z1627 u24 24) u30 30),Z5411,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2733 113),Z6472,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3506,(R (R Z7542 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨Z974,(R (R Z4791 u72 72) u103 103),Z974,Z974⟩,⟨(R Z1999 u40 40),(R (R (R Z5843 u42 42) u106 106) u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z3025 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4018 u72 72) u103 103),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1177 u88 88),(R Z5144 u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2347,Z6084,Z2347,Z2347⟩,⟨(R u127 Z3166 127),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4282 u103 103),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1427,(R (R (R Z5295 u42 42) u106 106) u120 120),Z1427,Z1427⟩,⟨(R u113 Z2575 113),Z6332,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,(R (R Z7406 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4640 u103 103) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R (R Z5492 u42 42) u106 106),Z1712,Z1712⟩,⟨(R Z2778 u38 38),Z6568,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3566,(R (R Z7565 u24 24) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4846 u72 72) u120 120),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2128,(R Z5867 u120 120),Z2128,Z2128⟩,⟨Z3079,Z7034,Z3079,Z3079⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4124,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1285 u90 90),(R Z5189 u112 112),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6152,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3213 94),(R Z7252 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z618,Z4312,Z618,Z618⟩,⟨(R u94 Z1479 94),(R (R Z5320 u42 42) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2635 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3375,(R (R Z7493 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z758,(R (R Z4668 u42 42) u106 106),Z758,Z758⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5649 u112 112),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u63 Z2826 63),Z6672,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3616,Z7656,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,Z7762,(R u65 Z22 65)⟩,⟨(R u26 Z879 26),(R Z4720 u112 112),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1871,(R (R (R Z5725 u42 42) u103 103) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2932 49),(R (R Z6765 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1064,(R (R Z4899 u72 72) u112 112),Z1064,Z1064⟩,⟨Z2238,Z5978,Z2238,Z2238⟩,⟨Z3113,Z7132,Z3113,Z3113⟩⟩,⟨⟨Z455,Z4186,Z455,Z455⟩,⟨Z1363,(R Z5219 u120 120),Z1363,Z1363⟩,⟨(R u113 Z2528 113),(R Z6210 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3253 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z686,(R (R Z4488 u42 42) u106 106),Z686,Z686⟩,⟨(R u94 (R Z1549 u90 90) 94),(R (R (R Z5390 u42 42) u103 103) u106 106),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2700,Z6420,Z2700,Z2700⟩,⟨Z3464,(R (R Z7527 u24 24) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z950,(R Z4768 u72 72),Z950,Z950⟩,⟨(R u102 Z1960 102),(R (R (R Z5817 u42 42) u103 103) u106 106),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u26 Z2980 26),(R Z6884 u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R Z272 u38 38),Z3907,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u94 Z1122 94),Z5083,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2303,(R Z6036 u82 82),Z2303,Z2303⟩,⟨(R u63 Z3138 63),(R Z7186 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4242 u120 120),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1394,(R (R Z5261 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u49 Z2545 49),Z6272,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3269 63),Z7341,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4530,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1644 94),(R (R Z5436 u42 42) u106 106),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2744 113),Z6480,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,(R (R Z7552 u24 24) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3771,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z984,(R Z4797 u72 72),Z984,Z984⟩,⟨Z2083,(R (R (R (R Z5847 u42 42) u106 106) u112 112) u120 120),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R (R Z6954 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4028 u72 72),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1236 26),(R (R Z5168 u103 103) u112 112),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2358,(R Z6102 u82 82),Z2358,Z2358⟩,⟨Z3185,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R u76 Z606 76),Z4290,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u76 Z1437 76),Z5301,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2597 49),(R (R Z6349 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,(R (R Z7410 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4649 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5601 u42 42) u106 106),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u102 Z2789 102),Z6588,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3575,Z7573,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z153,Z3827,Z153,Z153⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z4852 u42 42) u72 72) u106 106),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2134 u106 106),(R Z5871 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3088,(R Z7048 u82 82),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z411 1),Z4140,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u26 Z1291 26),Z5193,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2467,Z6168,Z2467,Z2467⟩,⟨(R u94 Z3219 94),(R Z7260 u82 82),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4343 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1483 94),(R (R Z5345 u42 42) u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2654,(R (R Z6384 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3393,(R (R Z7498 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z766 15),Z4676,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5658,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2860,Z6706,Z2860,Z2860⟩,⟨Z3620,Z7673,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,Z7845,(R u65 Z27 65)⟩,⟨Z917,Z4732,Z917,Z917⟩,⟨(R Z1896 u38 38),(R (R Z5732 u42 42) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1072,(R Z4903 u72 72),Z1072,Z1072⟩,⟨Z2248,Z5990,Z2248,Z2248⟩,⟨Z3118,Z7158,Z3118,Z3118⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4202,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1370,Z5241,Z1370,Z1370⟩,⟨(R u113 Z2532 113),(R Z6220 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4500 u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5399 u42 42) u106 106) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),Z6438,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,(R (R Z7531 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z964,(R Z4773 u72 72),Z964,Z964⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R (R Z5821 u42 42) u103 103) u106 106),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z3013 u90 90),(R Z6905 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u102 Z283 102),(R Z3978 u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1151 u24 24),(R (R Z5095 u42 42) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2318,(R (R Z6048 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R Z7197 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4250,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1399,Z5266,Z1399,Z1399⟩,⟨(R u49 Z2549 49),Z6292,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3273 63),Z7395,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,(R Z4543 u120 120),Z719,Z719⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5461 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2755,Z6534,Z2755,Z2755⟩,⟨Z3539,(R (R Z7557 u24 24) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z991 u24 24),(R Z4826 u72 72),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2102,(R (R (R Z5851 u42 42) u106 106) u120 120),Z2102,Z2102⟩,⟨(R u127 Z3056 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4036 u72 72) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1254,(R (R (R Z5174 u42 42) u106 106) u112 112),Z1254,Z1254⟩,⟨(R u102 Z2382 102),(R (R Z6116 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3200 u30 30),(R Z7223 u82 82),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4298 u112 112),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R Z1442 u90 90),(R (R Z5307 u112 112) u120 120),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2610 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,Z7448,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4654 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R (R Z5633 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u102 Z2799 102),Z6608,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3591,Z7588,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3831,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1037,(R (R (R (R Z4876 u42 42) u72 72) u103 103) u106 106),Z1037,Z1037⟩,⟨Z2192,Z5918,Z2192,Z2192⟩,⟨Z3094,(R (R Z7082 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z421 1),(R Z4158 u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1298 26),(R Z5200 u103 103),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2478 u40 40),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3224,(R Z7271 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z647 79),Z4426,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 Z1528 94),(R (R Z5356 u42 42) u106 106),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2670 u36 36),(R (R Z6390 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3412,(R (R Z7503 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z787 79),Z4688,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1854 100),(R (R (R Z5689 u42 42) u106 106) u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6717 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3637,Z7678,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,Z7683,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4700 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1859 100),Z5697,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2917 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3848,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1048,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),Z1048,Z1048⟩,⟨Z2204,Z5956,Z2204,Z2204⟩,⟨Z3105,(R (R Z7090 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z440 65),Z4170,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z5205 u120 120),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u49 Z2515 49),(R Z6186 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3241 63),(R Z7285 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4456 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1536 94),(R (R Z5366 u42 42) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2682,(R (R Z6398 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3451,(R (R Z7509 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z934,(R (R Z4760 u72 72) u103 103),Z934,Z934⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5737 u42 42) u106 106),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2956 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z247,Z3879,Z247,Z247⟩,⟨Z1083,(R Z5065 u103 103),Z1083,Z1083⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6012,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨Z3123,Z7171,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4225 u42 42) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1382,(R (R Z5251 u42 42) u106 106),Z1382,Z1382⟩,⟨(R u113 Z2537 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3262 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4512,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5407,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),Z6456,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R (R Z7537 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3760,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R Z4786 u72 72),Z970,Z970⟩,⟨(R u102 Z1975 102),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3018,(R Z6916 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z294 u72 72),(R Z3992 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1171,(R Z5140 u103 103),Z1171,Z1171⟩,⟨Z2343,Z6068,Z2343,Z2343⟩,⟨(R u127 Z3163 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4265,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1412,(R (R Z5292 u42 42) u106 106),Z1412,Z1412⟩,⟨(R u113 Z2570 113),Z6314,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R (R Z3316 u112 112) u120 120),(R (R Z7402 u24 24) u88 88),(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4634 u103 103) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5489 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2774 u38 38),Z6556,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3561,(R (R Z7562 u24 24) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3811,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1006,(R (R (R Z4842 u42 42) u72 72) u106 106),Z1006,Z1006⟩,⟨Z2121,(R Z5861 u120 120),Z2121,Z2121⟩,⟨Z3068,Z7028,Z3068,Z3068⟩⟩,⟨⟨(R Z375 u40 40),Z4121,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1280,Z5185,Z1280,Z1280⟩,⟨Z2401,Z6136,Z2401,Z2401⟩,⟨Z3209,(R Z7235 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z615 76),Z4308,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R Z1470 u30 30),Z5314,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2632 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,(R (R Z7489 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4660 u42 42) u106 106) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1799 100),(R Z5640 u120 120),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z2814 63),Z6656,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3613,Z7631,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,Z7687,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4712 u112 112) u120 120),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5705 u120 120),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2927 49),(R Z6752 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3860,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1057,(R Z4896 u72 72),Z1057,Z1057⟩,⟨Z2229,Z5970,Z2229,Z2229⟩,⟨Z3110,(R (R Z7094 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z449 65),(R Z4178 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1341,(R (R Z5215 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u113 Z2525 113),(R Z6200 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3250 127),(R Z7290 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z676,Z4468,Z676,Z676⟩,⟨(R u94 Z1546 94),(R Z5370 u120 120),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u100 Z2689 100),Z6410,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3458,(R (R Z7523 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z943,(R (R Z4765 u72 72) u120 120),Z943,Z943⟩,⟨(R u102 Z1957 102),(R (R Z5747 u112 112) u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u26 Z2969 26),Z6825,(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R Z269 u38 38),Z3884,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u94 Z1110 94),Z5071,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2300,Z6026,Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z7179 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4237 u112 112),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1390,(R Z5255 u120 120),Z1390,Z1390⟩,⟨(R u49 Z2542 49),Z6256,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3266 63),Z7338,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4525 u42 42) u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5413 u112 112),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2738 113),Z6474,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3510,(R (R Z7543 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3764,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z978,(R (R (R Z4792 u42 42) u72 72) u106 106),Z978,Z978⟩,⟨(R Z2001 u40 40),(R (R (R Z5844 u42 42) u106 106) u120 120),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3030 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4020 u72 72) u103 103),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1179 u88 88),(R Z5145 u120 120),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2348,Z6088,Z2348,Z2348⟩,⟨Z3175,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u76 Z603 76),(R Z4284 u103 103),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u76 Z1428 76),(R (R Z5296 u42 42) u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2593 u82 82),Z6336,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3320,(R (R Z7407 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),(R Z4644 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5493 u42 42) u106 106),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R Z2779 u38 38),Z6572,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3569,(R (R Z7566 u24 24) u88 88),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4847 u72 72),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2130 u106 106),Z5868,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4128,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1286 u90 90),(R Z5190 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6162,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3214,(R Z7254 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z619 15),(R Z4340 u103 103),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1480 94),(R Z5323 u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2636 113),(R (R Z6381 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,(R (R Z7495 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4669 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1846 100),(R Z5650 u120 120),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 Z2847 127),Z6676,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3617,Z7658,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,Z7766,(R u65 Z23 65)⟩,⟨(R u26 Z881 26),(R Z4724 u120 120),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1885,(R Z5727 u103 103),Z1885,Z1885⟩,⟨Z2935,Z6767,Z2935,Z2935⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1065,(R (R Z4900 u72 72) u112 112),Z1065,Z1065⟩,⟨Z2240,Z5980,Z2240,Z2240⟩,⟨Z3114,Z7140,Z3114,Z3114⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨Z1364,Z5235,Z1364,Z1364⟩,⟨(R u113 Z2529 113),(R Z6212 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3254 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,Z4492,Z689,Z689⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5395 u103 103),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u49 Z2701 49),Z6428,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3465,(R (R Z7528 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z951,(R Z4769 u72 72),Z951,Z951⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5818 u42 42) u103 103) u106 106),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2986 u42 42),(R (R Z6887 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z273 u38 38),Z3910,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5084 u112 112),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2304,Z6040,Z2304,Z2304⟩,⟨(R u63 Z3139 63),(R Z7187 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4244 u120 120),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1395 26),Z5263,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2546 49),Z6276,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3270 63),Z7342,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,(R Z4538 u112 112),Z715,Z715⟩,⟨(R u94 Z1645 94),(R (R Z5447 u42 42) u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2745 113),Z6488,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3531,(R (R Z7554 u24 24) u88 88),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z985,(R Z4798 u72 72),Z985,Z985⟩,⟨Z2095,(R (R (R Z5848 u42 42) u106 106) u112 112),Z2095,Z2095⟩,⟨(R u127 Z3049 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4030 u72 72),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1238 26),(R Z5170 u103 103),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2364,(R Z6104 u82 82),Z2364,Z2364⟩,⟨Z3188,(R Z7215 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u76 Z607 76),Z4292,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1438,Z5302,Z1438,Z1438⟩,⟨(R u49 Z2598 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,Z7411,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4650 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5603,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u102 Z2796 102),Z6596,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3578,Z7574,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3828,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1023,(R (R Z4855 u72 72) u112 112),Z1023,Z1023⟩,⟨Z2135,(R Z5872 u120 120),Z2135,Z2135⟩,⟨Z3091,(R Z7050 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z414 1),Z4142,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1292 26),Z5195,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2475 u40 40),(R Z6172 u82 82),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u94 Z3221 94),(R Z7261 u82 82),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4344 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R Z5348 u112 112),Z1490,Z1490⟩,⟨Z2658,(R (R Z6386 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3395,(R (R Z7499 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z767 15),(R Z4680 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5660 u120 120),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2870,Z6712,Z2870,Z2870⟩,⟨Z3632,Z7674,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,Z7846,(R u65 Z28 65)⟩,⟨Z922,(R Z4751 u72 72),Z922,Z922⟩,⟨(R u102 Z1905 102),(R (R Z5733 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2947 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1074,Z5057,Z1074,Z1074⟩,⟨(R (R (R Z2264 u12 12) u36 36) u42 42),Z5992,(R (R (R Z2264 u12 12) u36 36) u42 42),(R (R (R Z2264 u12 12) u36 36) u42 42)⟩,⟨Z3119,Z7159,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z486 76),Z4206,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1371,(R Z5243 u112 112),Z1371,Z1371⟩,⟨(R u113 Z2533 113),(R Z6226 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),(R (R Z7315 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4502 u120 120),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5400 u42 42) u106 106) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2712 49),Z6444,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3491,(R (R Z7533 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z965,(R (R (R Z4777 u42 42) u72 72) u106 106),Z965,Z965⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z5822 u42 42) u103 103) u106 106),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6907 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨Z290,(R Z3980 u72 72),Z290,Z290⟩,⟨(R Z1153 u24 24),(R (R Z5120 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2319,Z6052,Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R Z7198 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4251,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1401,Z5267,Z1401,Z1401⟩,⟨(R u49 Z2550 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3274 63),Z7396,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4546,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5463,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2757,Z6536,Z2757,Z2757⟩,⟨Z3540,(R (R Z7558 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z992 u24 24),(R (R (R Z4831 u42 42) u72 72) u106 106),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5852 u42 42) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3057 127),Z6959,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4038 u72 72) u120 120),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1261,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1261,Z1261⟩,⟨(R u102 Z2383 102),Z6118,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3201 u30 30),(R Z7224 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4300 u112 112),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1447,(R Z5308 u112 112),Z1447,Z1447⟩,⟨(R u113 Z2621 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,Z7479,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4656 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1783,(R (R (R Z5634 u42 42) u106 106) u112 112),Z1783,Z1783⟩,⟨(R Z2801 u120 120),Z6612,(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3593,Z7601,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3832,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1038,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1038,Z1038⟩,⟨Z2193,Z5922,Z2193,Z2193⟩,⟨Z3096,(R (R Z7083 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u1 Z424 1),(R Z4160 u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1302 26),(R (R Z5201 u42 42) u106 106),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R Z2479 u40 40),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3232 63),(R Z7278 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4442 u42 42) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1529 94),Z5357,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2671 u36 36),(R (R Z6391 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3415,(R (R Z7504 u24 24) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4692,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5690 u42 42) u106 106) u120 120),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6721,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3639,Z7679,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z7684,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4706,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1860 100),(R (R Z5702 u112 112) u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2920 49),Z6738,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1051,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1051,Z1051⟩,⟨Z2209,(R Z5962 u82 82),Z2209,Z2209⟩,⟨Z3106,(R (R Z7091 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z441 65),Z4172,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u26 Z1310 26) u30 30),Z5206,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u49 Z2518 49),(R Z6188 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3247 63),(R Z7286 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4458 u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u94 Z1540 94),Z5367,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u100 Z2683 100),(R (R Z6400 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3452,(R (R Z7510 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R (R Z4761 u42 42) u72 72) u106 106),Z935,Z935⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5743 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2958 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z249,Z3880,Z249,Z249⟩,⟨Z1086,(R (R Z5066 u42 42) u106 106),Z1086,Z1086⟩,⟨(R u76 Z2278 76),Z6016,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3124,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4226 u42 42) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1383,Z5252,Z1383,Z1383⟩,⟨(R u113 Z2538 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3263 127),Z7320,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4521 u103 103),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5408 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),Z6460,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3500,(R (R Z7538 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3761,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z972,(R Z4787 u72 72),Z972,Z972⟩,⟨Z1989,(R (R Z5841 u42 42) u106 106),Z1989,Z1989⟩,⟨(R u63 Z3019 63),(R (R Z6918 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z300,(R Z4002 u72 72),Z300,Z300⟩,⟨Z1174,(R (R Z5141 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2344,Z6072,Z2344,Z2344⟩,⟨(R u127 Z3164 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4267,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1425,(R (R Z5293 u42 42) u106 106),Z1425,Z1425⟩,⟨(R u113 Z2572 113),Z6316,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3317,(R (R Z7403 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4636 u103 103) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5490 u42 42) u106 106) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2776 u38 38),Z6564,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3563,(R (R Z7563 u24 24) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3813,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,(R Z4843 u72 72),Z1016,Z1016⟩,⟨Z2122,(R (R Z5863 u112 112) u120 120),Z2122,Z2122⟩,⟨Z3071,Z7030,Z3071,Z3071⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4122,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1282 u90 90),(R (R Z5187 u112 112) u120 120),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6140,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3210 94),(R Z7236 u82 82),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u76 Z616 76),Z4309,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R Z1471 u30 30),Z5315,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2633 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R (R Z7491 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4662 u42 42) u106 106) u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1800 100),(R (R Z5647 u112 112) u120 120),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z2815 63),Z6660,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3614,Z7647,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z7740,(R u65 Z20 65)⟩,⟨(R u26 Z875 26),(R Z4716 u112 112),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u100 Z1864 100),(R Z5706 u120 120),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2929 49),(R Z6754 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1058,(R Z4897 u72 72),Z1058,Z1058⟩,⟨Z2236,(R (R Z5974 u24 24) u88 88),Z2236,Z2236⟩,⟨Z3111,Z7104,Z3111,Z3111⟩⟩,⟨⟨(R u65 Z450 65),(R Z4180 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,Z5217,Z1356,Z1356⟩,⟨(R u113 Z2526 113),(R Z6202 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3251 127),(R Z7291 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z680,(R Z4482 u103 103),Z680,Z680⟩,⟨(R u94 (R Z1547 u90 90) 94),Z5371,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u100 Z2693 100),Z6412,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3460,(R (R Z7525 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3726,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z948,(R Z4766 u72 72),Z948,Z948⟩,⟨(R u102 Z1958 102),(R Z5748 u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u26 Z2972 26),Z6826,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z270 u38 38),Z3885,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u94 Z1111 94),Z5072,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2301,Z6028,Z2301,Z2301⟩,⟨(R u63 Z3136 63),(R Z7183 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4239 u112 112),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1392,Z5257,Z1392,Z1392⟩,⟨(R u49 Z2543 49),Z6260,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3267 63),Z7339,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4526 u42 42) u106 106),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1629 u30 30),(R Z5414 u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2739 113),Z6476,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,(R (R Z7544 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3765,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,(R Z4793 u72 72),Z979,Z979⟩,⟨(R Z2002 u40 40),(R (R Z5845 u42 42) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3031 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4022 u42 42) u72 72) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1180 u88 88),Z5147,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2351,Z6094,Z2351,Z2351⟩,⟨Z3177,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4286 u42 42) u106 106),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1429,(R (R Z5297 u42 42) u106 106),Z1429,Z1429⟩,⟨Z2594,Z6344,Z2594,Z2594⟩,⟨Z3321,(R (R Z7408 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z743 79),(R Z4646 u103 103),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5594 u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u102 Z2787 102),Z6580,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3572,Z7569,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R Z1020 u82 82),(R Z4848 u72 72),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2131 u106 106),(R (R Z5869 u112 112) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3086,(R Z7040 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z406,Z4132,Z406,Z406⟩,⟨Z1287,(R Z5191 u120 120),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6164,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3216 94),(R Z7255 u82 82),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4341 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1481 94),Z5341,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2647,(R (R Z6382 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3380,(R (R Z7496 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4670 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1847 100),(R Z5651 u120 120),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2850 127),Z6684,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,Z7659,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7768,(R u65 Z24 65)⟩,⟨(R u26 Z882 26),(R Z4726 u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1886,(R (R Z5729 u103 103) u120 120),Z1886,Z1886⟩,⟨(R u113 Z2940 113),Z6776,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1070,(R (R Z4901 u72 72) u120 120),Z1070,Z1070⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨Z3115,Z7141,Z3115,Z3115⟩⟩,⟨⟨(R u26 Z465 26),Z4190,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1366,Z5236,Z1366,Z1366⟩,⟨(R u113 Z2530 113),(R Z6216 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3255 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4496,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R (R Z5397 u42 42) u106 106),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u49 Z2705 49),Z6432,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3467,(R (R Z7529 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R Z4771 u72 72),Z960,Z960⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R (R (R Z5819 u42 42) u103 103) u106 106) u112 112),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2992,(R (R (R Z6903 u24 24) u82 82) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z281,(R Z3943 u103 103),Z281,Z281⟩,⟨Z1129,Z5087,Z1129,Z1129⟩,⟨Z2312,Z6042,Z2312,Z2312⟩,⟨(R u63 Z3140 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4246,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1396 26),(R Z5264 u112 112),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2547 49),Z6280,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3271 63),Z7389,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4541 u120 120),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1657 u88 88),(R Z5456 u103 103),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2750,Z6490,Z2750,Z2750⟩,⟨Z3536,(R (R Z7555 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z986,(R Z4802 u72 72),Z986,Z986⟩,⟨Z2096,(R (R (R Z5849 u42 42) u106 106) u112 112),Z2096,Z2096⟩,⟨(R u127 Z3050 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4032 u72 72),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1239 26),(R (R Z5172 u42 42) u106 106),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6108,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3194,(R Z7218 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u76 Z608 76),Z4295,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1439 76),(R Z5304 u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2608 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3326,Z7419,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4652 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5606,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2797,Z6598,Z2797,Z2797⟩,⟨Z3579,Z7575,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3829,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1025,(R (R Z4856 u72 72) u120 120),Z1025,Z1025⟩,⟨Z2189,Z5890,Z2189,Z2189⟩,⟨Z3092,(R (R Z7054 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z415 1),Z4144,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1296 26),Z5196,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2476 u40 40),(R Z6174 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u94 Z3222 94),(R Z7264 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4356 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1492,Z5350,Z1492,Z1492⟩,⟨Z2660,(R (R Z6388 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3397,(R (R Z7500 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z768 15),(R Z4682 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R (R Z5680 u42 42) u103 103) u106 106),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R Z2881 u24 24),Z6713,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3633,Z7676,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,Z7848,(R u65 Z29 65)⟩,⟨Z924,(R Z4755 u72 72),Z924,Z924⟩,⟨(R u102 Z1906 102),(R (R (R Z5734 u42 42) u106 106) u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2952 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3875,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1075,Z5060,Z1075,Z1075⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),Z5996,(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨Z3120,Z7163,Z3120,Z3120⟩⟩,⟨⟨(R u76 Z496 76),Z4210,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1375,Z5245,Z1375,Z1375⟩,⟨(R u113 Z2534 113),(R Z6228 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3259 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4504 u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5401 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2717 49),Z6446,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3493,(R (R Z7534 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z966,(R (R Z4780 u72 72) u112 112),Z966,Z966⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5828 u103 103) u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6913 u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3982 u72 72),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1154 u24 24),(R Z5124 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2328,Z6054,Z2328,Z2328⟩,⟨(R u127 Z3153 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z593 76),Z4252,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u26 Z1405 26),(R (R (R Z5285 u42 42) u103 103) u106 106),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u49 Z2551 49),(R (R Z6296 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3291 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4622 u42 42) u103 103) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5481 u42 42) u103 103) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2764,Z6540,Z2764,Z2764⟩,⟨Z3542,(R (R Z7559 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z995 u24 24),(R Z4832 u72 72),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2105 u42 42),(R Z5858 u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3061 127),Z6977,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z354,(R (R Z4040 u72 72) u120 120),Z354,Z354⟩,⟨Z1273,(R (R Z5176 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2384,Z6120,Z2384,Z2384⟩,⟨(R Z3202 u30 30),(R Z7226 u82 82),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4302 u120 120),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1467,(R Z5309 u112 112),Z1467,Z1467⟩,⟨(R u113 Z2622 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,Z7481,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4657 u42 42) u106 106) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z5635 u42 42) u106 106) u120 120),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2806,Z6616,Z2806,Z2806⟩,⟨Z3594,Z7619,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3835,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1044,(R (R (R Z4883 u42 42) u72 72) u106 106),Z1044,Z1044⟩,⟨Z2197,Z5934,Z2197,Z2197⟩,⟨Z3099,(R (R Z7085 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4162 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1303 26),Z5202,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u49 Z2509 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3234 63),(R Z7279 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4444 u42 42) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1530 94),Z5361,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R Z2672 u36 36),(R (R Z6392 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3417,(R (R Z7506 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z811,(R Z4694 u112 112),Z811,Z811⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5691 u42 42) u106 106),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6723,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3641,Z7680,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35973 ok35973)
