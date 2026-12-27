import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s38110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 828739303156154380) (lf 57349)) (node (lf 14832378013) (lf 107214866481210) (lf 1044956066809086040) (lf 14832378013)) (node (lf 1663171) (lf 136347495268392) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 990896931314827284) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1122313) (lf 3162439) (lf 7453367392674450538516) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 79167790317584) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212802) (lf 1116992771199516716) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911023) (lf 1004423674591936554) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 3252619) (lf 8707854084876131860516) (lf 5301985295)) (node (lf 32439150206995) (lf 119856968712236) (lf 32439150206995) (lf 32439150206995)) (node (lf 120960373522580) (lf 9150548930943806783542) (lf 120960373522580) (lf 120960373522580)) (node (lf 16577781975) (lf 1004423677276291154) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 981891931620196380) (lf 8117459203021131530290) (lf 10537312389)) (node (lf 31339772813353) (lf 85766202261532) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 860280996443275272) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 882780299661443080) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1335431) (lf 3309861) (lf 7748542315054057996300) (lf 1335431)) (node (lf 1826977) (lf 117658683621440) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 102259682132008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465800) (lf 891817740586237988) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 684626317392527492) (lf 3440975) (lf 7305658340891777351716) (lf 684626317392527492)) (node (lf 57727112224777) (lf 900799095143661584) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124504285601153036) (lf 117653516156972) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177961) (lf 1004423675128807474) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784712) (lf 3473791) (lf 8560172046994641551398) (lf 1224996691971784712)) (node (lf 8929061901273685835922) (lf 837769596450062390) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901719) (lf 963883575726948416) (lf 8120901719) (lf 8120901719)) (node (lf 17249018089) (lf 6789032397843495747592) (lf 17249018089) (lf 17249018089))) (node (node (lf 101715094462613) (lf 107214463729708) (lf 8560172056890246201400) (lf 101715094462613)) (node (lf 1116994424628740248) (lf 981870486713892892) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990887) (lf 990896930509520904) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 6051198665889813790732) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483200005) (lf 3162419) (lf 6567779561946705330196) (lf 2483200005)) (node (lf 270353) (lf 117660831105100) (lf 270353) (lf 270353)) (node (lf 57729259987013) (lf 119852807847976) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 860285396503117862) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3318163) (lf 7453286336677250744356) (lf 11476787339)) (node (lf 1053944578863022218) (lf 9298140877041540218896) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174882961) (lf 9150404814656219037748) (lf 16174882961) (lf 16174882961)) (node (lf 16577880243) (lf 1044940129259290680) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 95668451606574) (lf 7305793452179133595690) (lf 3422724115)) (node (lf 12416622757) (lf 131951596798016) (lf 12416622757) (lf 12416622757)) (node (lf 138003407855819) (lf 9298140907827865796680) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 7305649318299359805448) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107127827) (lf 138549404860460) (lf 891820484265033796) (lf 6107127827)) (node (lf 102816351084699) (lf 85767007764508) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906709733) (lf 882810539720867852) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 7305649320498383061004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3506491) (lf 6789203541226405904404) (lf 4764803079)) (node (lf 88253503491431971867082756) (lf 1135043458626453624) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13490495625) (lf 837765192095219756) (lf 13490495625) (lf 13490495625)) (node (lf 1135039063399416036) (lf 1062954526560845862) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81000834017453136196747268) (lf 3228009) (lf 8707745998485074772004) (lf 81000834017453136196747268)) (node (lf 16040452267) (lf 10201071656) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 7896134304032744914996) (lf 14698602707) (lf 14698602707)) (node (lf 2072805) (lf 1004413780866187334) (lf 2072805) (lf 2072805))) (node (node (lf 10182836931262867980292) (lf 136350381834360) (lf 8707908131370195288106) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 963883580156198990) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369885) (lf 9150566962934502342742) (lf 8389369885) (lf 8389369885)) (node (lf 16980599005) (lf 7453250292487068925960) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129237020685) (lf 927840490224205876) (lf 8707773038774536716358) (lf 51129237020685)) (node (lf 516155) (lf 8043744272225569259548) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 1004393986301149204) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 7231889365801174908940) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 155655) (lf 3473693) (lf 7305793435686459179020) (lf 155655)) (node (lf 14832345229) (lf 963877535123947578) (lf 14832345229) (lf 14832345229)) (node (lf 11953832472922519257092) (lf 98960341893160) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751488355205487591464) (lf 1062954525352886292) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9740061023700435124228) (lf 3293511) (lf 8560181044298291658772) (lf 9740061023700435124228)) (node (lf 1035927981531652258) (lf 79169937801232) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 113254932676652) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186217) (lf 860288695843356722) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892722831) (lf 3539321) (lf 8707628905994274553894) (lf 13892722831)) (node (lf 63225610002451) (lf 963865987970154542) (lf 63225610002451) (lf 63225610002451)) (node (lf 48934106488855) (lf 109956263641152) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 122610311200856) (lf 2039929) (lf 2039929))) (node (node (lf 3691175955) (lf 10939105320) (lf 8117513246216660074546) (lf 3691175955)) (node (lf 66524279136297) (lf 981870486713860124) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 860288693024784392) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 8560181037701221892104) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1597579) (lf 3309863) (lf 8707773006888699510796) (lf 1597579)) (node (lf 1826971) (lf 131954482479168) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 119852807749672) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742763) (lf 945860936114782244) (lf 7315742763) (lf 7315742763))) (node (node (lf 900803498022609030) (lf 3162451) (lf 8560036937906308562980) (lf 900803498022609030)) (node (lf 1400875) (lf 1116971880478670864) (lf 1400875) (lf 1400875)) (node (lf 1504245711217672206) (lf 138546787221548) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 2105585) (lf 1062972119552196658) (lf 2105585) (lf 2105585))) (node (node (lf 1187983) (lf 89619861667856) (lf 1062940778773020710) (lf 1187983)) (node (lf 29140480991253) (lf 927841588997636150) (lf 29140480991253) (lf 29140480991253)) (node (lf 51133398278219) (lf 1135026961187029056) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315186360) (lf 630578720528236552) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715094446217) (lf 10939269164) (lf 8707755016679445807160) (lf 101715094446217)) (node (lf 1531963) (lf 783712102170083356) (lf 1531963) (lf 1531963)) (node (lf 1925315) (lf 1062954524547579912) (lf 1925315) (lf 1925315)) (node (lf 1056889) (lf 6789068428839538032652) (lf 1056889) (lf 1056889)))) (node (node (node (lf 10000343173) (lf 3375413) (lf 7748371182666264117268) (lf 10000343173)) (node (lf 10805780625) (lf 136352529055820) (lf 10805780625) (lf 10805780625)) (node (lf 57729259986953) (lf 1117005965339246632) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930605) (lf 882810541465698342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3473761) (lf 7453313358275015016484) (lf 13624500363)) (node (lf 59926403964941) (lf 85772108038172) (lf 59926403964941) (lf 59926403964941)) (node (lf 16107815056) (lf 927840484519837748) (lf 16107815056) (lf 16107815056)) (node (lf 16980582643) (lf 1004411581708681284) (lf 16980582643) (lf 16980582643))) (node (node (lf 82814444134824463330082835) (lf 102265521373242) (lf 8707746001783609655338) (lf 82814444134824463330082835)) (node (lf 12416622757) (lf 927851484602286152) (lf 12416622757) (lf 12416622757)) (node (lf 8191345281055680184474) (lf 1135020364117164108) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2072701) (lf 8560027915313891016712) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 95668450885678) (lf 909834882774548548) (lf 10537361547)) (node (lf 12550840477) (lf 900805692481929244) (lf 12550840477) (lf 12550840477)) (node (lf 1941733) (lf 1004413776973873164) (lf 1941733) (lf 1941733)) (node (lf 3293443) (lf 8117306059743079727116) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 8117369114535909539860) (lf 4765048839)) (node (lf 98967120789636) (lf 819738704729260048) (lf 98967120789636) (lf 98967120789636)) (node (lf 1663051) (lf 837768490630152236) (lf 1663051) (lf 1663051)) (node (lf 138554573168868) (lf 860288695306485802) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 702640716170477700) (lf 3178861) (lf 8560181053094384680996) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 117657945423912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569875) (lf 9298122882434240004148) (lf 14698569875) (lf 14698569875)) (node (lf 1135043461781422260) (lf 1044943978019749958) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 10182836931262867980292) (lf 107212853018652) (lf 7748461271151486107698) (lf 10182836931262867980292)) (node (lf 135802102669463) (lf 1080981568514555990) (lf 135802102669463) (lf 135802102669463)) (node (lf 139103053766813) (lf 122606552866852) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050845) (lf 7231925392399170682888) (lf 17249050845) (lf 17249050845))) (node (node (lf 10478164982626875817996) (lf 1116991674574110772) (lf 8707854103567829532742) (lf 10478164982626875817996)) (node (lf 1564855) (lf 9298275991627431346204) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 1004400583371014164) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 765688908372852748) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 8117450174931155845132) (lf 77978150488493595035746308)) (node (lf 270351) (lf 109955995140131) (lf 270351) (lf 270351)) (node (lf 15369576645) (lf 1116991671687872552) (lf 15369576645) (lf 15369576645)) (node (lf 136904835915977) (lf 860280998322323492) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9740205152083120300038) (lf 3260747) (lf 990873288056700948) (lf 9740205152083120300038)) (node (lf 31338833174565) (lf 79169937834000) (lf 31338833174565) (lf 31338833174565)) (node (lf 59929625469003) (lf 138546787123244) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657395039200723052) (lf 1004410480989077554) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13892706439) (lf 3391869) (lf 7231952430489609371686) (lf 13892706439)) (node (lf 92487031319405306755432466) (lf 900818891721736244) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211661586583) (lf 1117002666804314176) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 129757338239064) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282175639) (lf 10939367464) (lf 8560280139982768406578) (lf 12282175639)) (node (lf 66524816023593) (lf 810733698323677212) (lf 66524816023593) (lf 66524816023593)) (node (lf 942115) (lf 891817738707189768) (lf 942115) (lf 942115)) (node (lf 2023663) (lf 8560199052099731406856) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1089541) (lf 3195179) (lf 990868890010189836) (lf 1089541)) (node (lf 1564815) (lf 109964249628744) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 927851479636181032) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 990896932388569124) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885787659) (lf 3293523) (lf 7305676355290286866468) (lf 2885787659)) (node (lf 90068884532266470469812234) (lf 9298059812248247402512) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16040714443) (lf 1135026961187029036) (lf 16040714443) (lf 16040714443)) (node (lf 8255332435) (lf 891817741928415288) (lf 8255332435) (lf 8255332435))) (node (node (lf 1187981) (lf 107212047908880) (lf 7453286339975785627690) (lf 1187981)) (node (lf 12416622771) (lf 900822190256619578) (lf 12416622771) (lf 12416622771)) (node (lf 12765561280206010400794) (lf 981894675969966152) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8255332443) (lf 6789068426640514777096) (lf 8255332443) (lf 8255332443))) (node (node (lf 828750302635278484) (lf 10939367468) (lf 8707773031077955321912) (lf 828750302635278484)) (node (lf 11585104751532957909018) (lf 810733699934355484) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8929278100447367282850) (lf 860277698176778252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056833) (lf 666609716570521612) (lf 1056833) (lf 1056833)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 6567788569145960087572) (lf 11074117765)) (node (lf 352291) (lf 1080981571400237142) (lf 352291) (lf 352291)) (node (lf 57730333745161) (lf 1135024762163740712) (lf 57730333745161) (lf 57730333745161)) (node (lf 110016824881924623630630956) (lf 945860936248999974) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 42332338626565) (lf 3162467) (lf 8560118002699601379364) (lf 42332338626565)) (node (lf 1351139264859242508) (lf 981870490875019292) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 63228026216531) (lf 1135006070465888308) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980533429) (lf 1004418178778546244) (lf 16980533429) (lf 16980533429))) (node (node (lf 14161191059) (lf 109961363914787) (lf 7748542331546732412970) (lf 14161191059)) (node (lf 1482901) (lf 1117002668952191048) (lf 1482901) (lf 1482901)) (node (lf 1810525) (lf 1117012562409111628) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 7453232278088559411208) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14698111123) (lf 963865988708352046) (lf 8707809066472044118084) (lf 14698111123)) (node (lf 12483723420) (lf 9298059818845317169180) (lf 12483723420) (lf 12483723420)) (node (lf 1876133) (lf 122604942458892) (lf 1876133) (lf 1876133)) (node (lf 3490055) (lf 6567788564747913576460) (lf 3490055) (lf 3490055)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 7305739396888977145876) (lf 11208302727)) (node (lf 1026919682161262724) (lf 981868291314892816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 58829979623499) (lf 963869282075574316) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449731119) (lf 891817740988891178) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771571798148) (lf 3285391) (lf 8117477209723059650596) (lf 85771571798148)) (node (lf 16107552912) (lf 138548666662952) (lf 16107552912) (lf 16107552912)) (node (lf 14832787605) (lf 9298276004821570879540) (lf 14832787605) (lf 14832787605)) (node (lf 8121147447) (lf 1004418179181199434) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 878301993364799516) (lf 7453367409167124955186) (lf 10268876947)) (node (lf 135801968320663) (lf 1117012564556841050) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827031) (lf 14965997631) (lf 1827031) (lf 1827031)) (node (lf 16980484317) (lf 7453313342881852227592) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537361557) (lf 878304194132918326) (lf 990902974870650954) (lf 10537361557)) (node (lf 1441222253865320480) (lf 102258474057768) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 9076870068535266164902) (lf 1004410478975811604) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 7231925394598193938444) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 891789697939456012) (lf 1335429)) (node (lf 1319067) (lf 10939367488) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 900819985864507432) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803273) (lf 860288694903832612) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110511187370119) (lf 3391821) (lf 8707908119275567382548) (lf 110511187370119)) (node (lf 57728185999399) (lf 810727102059282448) (lf 57728185999399) (lf 57728185999399)) (node (lf 51132458639373) (lf 1080973869248479276) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194345) (lf 1004418177570586674) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035172900632860393480) (lf 3539325) (lf 8117396146029278461990) (lf 10035172900632860393480)) (node (lf 6863008549520194945170) (lf 981883685014552628) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568553951382) (lf 119852807848000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445145505848) (lf 1062977070374420584) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14429642887) (lf 136350381572136) (lf 7453367412465659838520) (lf 14429642887)) (node (lf 136901614297241) (lf 900805692213264412) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990885) (lf 945860934235734024) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 1062924286098604040) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630585349) (lf 3506477) (lf 8707854071681992327180) (lf 4630585349)) (node (lf 2214830097) (lf 1117002671837872200) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 1117002666804314152) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 1062954526426628132) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 3293529) (lf 8560054952304818077732) (lf 9597722763)) (node (lf 129204361715851) (lf 1134986279256686608) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 963865983540887598) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056435) (lf 1004418177973239864) (lf 2056435) (lf 2056435))) (node (node (lf 1319057) (lf 1135014318145765392) (lf 828755795830571050) (lf 1319057)) (node (lf 1482931) (lf 10201169984) (lf 1482931) (lf 1482931)) (node (lf 121510733439131) (lf 8043744296414825070664) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599003) (lf 6125057697579801018376) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 119857706909740) (lf 8560280143281303289912) (lf 1269787)) (node (lf 16845856947) (lf 7379517370382741323804) (lf 16845856947) (lf 16845856947)) (node (lf 7047258149) (lf 860285394758287372) (lf 7047258149) (lf 7047258149)) (node (lf 141304157634800) (lf 6272631652368769122316) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 13221798021) (lf 3277113) (lf 6567806583544469602324) (lf 13221798021)) (node (lf 1400995) (lf 1117012567442522202) (lf 1400995) (lf 1400995)) (node (lf 15638012103) (lf 1135039055815114792) (lf 15638012103) (lf 15638012103)) (node (lf 110016824881924623227781164) (lf 990896932522786854) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 42334217805837) (lf 3309923) (lf 7748515306650433257508) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 10200907816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668972421186) (lf 963869282075770932) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16980582581) (lf 1044957722250641476) (lf 16980582581) (lf 16980582581))) (node (node (lf 14161240211) (lf 113262785134670) (lf 8707773023381373927466) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 119856968712268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605901) (lf 8855401038958056620110) (lf 68725718605901) (lf 68725718605901)) (node (lf 16980599005) (lf 8707610875103090622472) (lf 16980599005) (lf 16980599005))) (node (node (lf 8043618171440365453450) (lf 98966985769012) (lf 8560280149878373056580) (lf 8043618171440365453450)) (node (lf 138550948823196) (lf 1080949679992700956) (lf 138550948823196) (lf 138550948823196)) (node (lf 7047274535) (lf 1062972117002059788) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 747674509863337996) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 8117396136133673811988) (lf 11208417415)) (node (lf 30239724199943) (lf 702640711002193936) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291233316286277107722) (lf 837769590141796396) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194287) (lf 1004418177033715754) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3457393) (lf 990882084149723172) (lf 5301739535)) (node (lf 1466419) (lf 109961363914796) (lf 1466419) (lf 1466419)) (node (lf 1810629) (lf 1116992771199598646) (lf 1810629) (lf 1810629)) (node (lf 16712130775) (lf 1044957722653294666) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537345173) (lf 85767007526940) (lf 8560172053591711318066) (lf 10537345173)) (node (lf 9076653869361651826838) (lf 1135043455740772472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520221224992) (lf 860277697908342792) (lf 193520221224992) (lf 193520221224992)) (node (lf 1007727) (lf 8560117987306438590472) (lf 1007727) (lf 1007727))) (node (node (lf 88521223348365) (lf 981891933365026870) (lf 8707854105766852788298) (lf 88521223348365)) (node (lf 614467) (lf 113254932512808) (lf 614467) (lf 614467)) (node (lf 66528037642313) (lf 1004413777510744084) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195157) (lf 8560090967907697573900) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 90117) (lf 3244315) (lf 8117396131735627300876) (lf 90117)) (node (lf 10537312397) (lf 107214866579514) (lf 1062970465587003480) (lf 10537312397)) (node (lf 1728707) (lf 138546786959400) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 1004423673115541524) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 22541129293831) (lf 3211591) (lf 8117450179329202356244) (lf 22541129293831)) (node (lf 100617059360903) (lf 819734300642836496) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982089117834) (lf 102259682132012) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040714415) (lf 1044940128319766570) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 3375481) (lf 8707908128071660404772) (lf 9731956875)) (node (lf 63225878454323) (lf 131951596797996) (lf 63225878454323) (lf 63225878454323)) (node (lf 1761367) (lf 900822184887844922) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 1044957723190165586) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147990677) (lf 1080953531236483100) (lf 7748542335944778924082) (lf 12147990677)) (node (lf 66524279136309) (lf 900805692213231644) (lf 66524279136309) (lf 66524279136309)) (node (lf 876645) (lf 1004396184519131144) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 8560172030501967134728) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597575) (lf 3326245) (lf 909804096448970764) (lf 1597575)) (node (lf 1269911) (lf 117660831105088) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 109955995140136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621449416) (lf 1004411579561197604) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 7379382255801213173892) (lf 3457359) (lf 7453232293481722200100) (lf 7379382255801213173892)) (node (lf 57728185999369) (lf 79169937997840) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 119852807847980) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 1044940128856637490) (lf 1974509) (lf 1974509))) (node (node (lf 1224996691971768328) (lf 3506559) (lf 8707745999584586399782) (lf 1224996691971768328)) (node (lf 1482805) (lf 100065759199286) (lf 1482805) (lf 1482805)) (node (lf 8120901705) (lf 981902372551442496) (lf 8120901705) (lf 8120901705)) (node (lf 17249018041) (lf 7231754255613330292744) (lf 17249018041) (lf 17249018041))) (node (node (lf 101715094462601) (lf 100066497314860) (lf 8707746009480191049784) (lf 101715094462601)) (node (lf 1116994424628740248) (lf 1080949679992438812) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1892547) (lf 1004423672310235144) (lf 1892547) (lf 1892547)) (node (lf 1056893) (lf 6124985642184786214924) (lf 1056893) (lf 1056893)))) (node (node (node (lf 4630683653) (lf 3195187) (lf 6789140490831622602772) (lf 4630683653)) (node (lf 532513) (lf 119859854393420) (lf 532513) (lf 532513)) (node (lf 40136939708425) (lf 136347495530536) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 1004400584578973734) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3375457) (lf 7748434241857140441124) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 85772107841564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16107815112) (lf 9150422829054728552500) (lf 16107815112) (lf 16107815112)) (node (lf 16846315731) (lf 1044957721445335096) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 107214061895726) (lf 7453367404769078444074) (lf 5570207763)) (node (lf 12416622741) (lf 136349643374656) (lf 12416622741) (lf 12416622741)) (node (lf 120410684874907) (lf 9298276015816687157320) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 7453223270889304653832) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 810743601377476654) (lf 8560181070686570725444) (lf 6107389979)) (node (lf 138001260109979) (lf 963856087936139292) (lf 138001260109979) (lf 138001260109979)) (node (lf 1908965) (lf 1004410478438940684) (lf 1908965) (lf 1908965)) (node (lf 3227907) (lf 7453223273088327909388) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3522875) (lf 7231925398996240449556) (lf 4764852231)) (node (lf 88255274378863047984037892) (lf 83572547715088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595131529) (lf 95661806960684) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957302051044) (lf 1062972118746890278) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 86321394720907) (lf 3260777) (lf 7453376408669798318116) (lf 86321394720907)) (node (lf 11745419407) (lf 109961363914792) (lf 11745419407) (lf 11745419407)) (node (lf 16309215443) (lf 9150512901047276126260) (lf 16309215443) (lf 16309215443)) (node (lf 16980418741) (lf 1004418178912763974) (lf 16980418741) (lf 16980418741))) (node (node (lf 1243008891726479364) (lf 136352529318008) (lf 7231952437086679138354) (lf 1243008891726479364)) (node (lf 135802102669491) (lf 1117005967487074382) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725718491165) (lf 9298140915524447191126) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105597) (lf 8560054936911655288840) (lf 2105597) (lf 2105597))) (node (node (lf 10477894764999764770828) (lf 963877534721294388) (lf 1044943972181147718) (lf 10477894764999764770828)) (node (lf 516151) (lf 9150548916650155622428) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 860280997248581652) (lf 15638257863) (lf 15638257863)) (node (lf 3260685) (lf 7305676342096147333132) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 286727) (lf 3490077) (lf 7453367388276404027404) (lf 286727)) (node (lf 8117288054694580748428) (lf 1116994973108994106) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 97926681079912863791333380) (lf 900818886352863272) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205353373736) (lf 1062972117538930708) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9740205138888510980100) (lf 3342663) (lf 8117477200926966628372) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 1116971880478474256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688581) (lf 117653516058668) (lf 51132458688581) (lf 51132458688581)) (node (lf 13577380161132323242088) (lf 1004403883919212594) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3187075) (lf 7231925408891845099558) (lf 11745222795)) (node (lf 63225878437907) (lf 1116988375301029934) (lf 63225878437907) (lf 63225878437907)) (node (lf 47834326425623) (lf 927851479636181056) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440295513) (lf 127556167467096) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838921751) (lf 10939269160) (lf 8707809056576439468082) (lf 5838921751)) (node (lf 35737953542185) (lf 1116978477548240924) (lf 35737953542185) (lf 35737953542185)) (node (lf 843843) (lf 1004403881100640264) (lf 843843) (lf 843843)) (node (lf 2056431) (lf 8707754990291166740488) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1335443) (lf 3326247) (lf 8117513225325939146764) (lf 1335443)) (node (lf 1237135) (lf 136350381572160) (lf 1237135) (lf 1237135)) (node (lf 127008023060679) (lf 136347495432232) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266891) (lf 1004418176631062564) (lf 8255266891) (lf 8255266891))) (node (node (lf 900803498022609028) (lf 3195219) (lf 8707610890496253411364) (lf 900803498022609028)) (node (lf 32438747504683) (lf 900799095412162576) (lf 32438747504683) (lf 32438747504683)) (node (lf 1504262753983479822) (lf 963883575726948396) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1990771) (lf 882806686598291512) (lf 1990771) (lf 1990771))) (node (node (lf 9731940489) (lf 89619861700624) (lf 8560280133385698639910) (lf 9731940489)) (node (lf 31339638464533) (lf 981884784526180406) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398212635) (lf 1135039055815114816) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 8117197971152999383048) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349897) (lf 13086752812) (lf 909828285704781880) (lf 101715631349897)) (node (lf 32439015923739) (lf 6715425576528734748700) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925283) (lf 1062972116733624328) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 7231790286609372577804) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 738671708655091732) (lf 11074084997)) (node (lf 88521156264080) (lf 138551552344140) (lf 88521156264080) (lf 88521156264080)) (node (lf 57730333745221) (lf 1135020364117164072) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722466349) (lf 1004410480183771174) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7453250302387237781643) (lf 3490145) (lf 7748461263454904713252) (lf 7453250302387237781643)) (node (lf 59926403915789) (lf 900805697582202908) (lf 59926403915789) (lf 59926403915789)) (node (lf 131955221397648) (lf 963869282075672628) (lf 131955221397648) (lf 131955221397648)) (node (lf 2040051) (lf 909834889686761540) (lf 2040051) (lf 2040051))) (node (node (lf 10134659219) (lf 107214867202106) (lf 7453376411968333201450) (lf 10134659219)) (node (lf 12416622741) (lf 963880281621315656) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956933029675162) (lf 981902372551442508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227553884) (lf 8707601867903835865096) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12550643867) (lf 107214061174830) (lf 8117477227315245695044) (lf 12550643867)) (node (lf 16980074677) (lf 7896107269240841109532) (lf 16980074677) (lf 16980074677)) (node (lf 15906676933) (lf 945860934504169484) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 8560027917512914272268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79187223900077411688054791) (lf 3440961) (lf 8560090972305744085012) (lf 79187223900077411688054791)) (node (lf 125356406513826) (lf 83572547911696) (lf 125356406513826) (lf 125356406513826)) (node (lf 50033081294923) (lf 98960341893164) (lf 50033081294923) (lf 50033081294923)) (node (lf 1957999) (lf 1004403883382341674) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 3244397) (lf 8707755005684329529380) (lf 79174300680324)) (node (lf 16174669969) (lf 119856968712232) (lf 16174669969) (lf 16174669969)) (node (lf 8929206034056095482002) (lf 9150566944242804670516) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 1044957722384859206) (lf 2023543) (lf 2023543))) (node (node (lf 1243022086335799300) (lf 89620667007004) (lf 828760193877082162) (lf 1243022086335799300)) (node (lf 100617327796375) (lf 1117010365533585494) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 122606687084582) (lf 16980353181) (lf 16980353181)) (node (lf 16980484317) (lf 8117369107938839773192) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164980977407000588) (lf 1116999922052169780) (lf 8707908146763358076998) (lf 10478164980977407000588)) (node (lf 1564847) (lf 95660598984744) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 860288693830090772) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 8117333081340843999244) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 8560172032700990390284) (lf 1106053)) (node (lf 221207) (lf 109962102112320) (lf 221207) (lf 221207)) (node (lf 13490495621) (lf 1135006070465789992) (lf 13490495621) (lf 13490495621)) (node (lf 136905372803301) (lf 1004396186398179364) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9740205152083120300036) (lf 3293515) (lf 1062930883168370708) (lf 9740205152083120300036)) (node (lf 22542605918217) (lf 963849490866208784) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132458688525) (lf 109956263641132) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723048) (lf 891817741525762098) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 3416479) (lf 7305739406784581795878) (lf 13892968591)) (node (lf 102816619602099) (lf 98966247669812) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116066455) (lf 1135017065582231616) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259417176) (lf 1044957723861254236) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 14429659287) (lf 117658683621416) (lf 8707854092572713254962) (lf 14429659287)) (node (lf 11511056563710617616424) (lf 819740897712635932) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 106994141370981130044981282) (lf 1004411577682149384) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 8707773004689676255240) (lf 2023647) (lf 2023647)))) (node (node (node (lf 872488965) (lf 3309867) (lf 1044912086343942156) (lf 872488965)) (node (lf 1826959) (lf 963880277192015907) (lf 1826959) (lf 1826959)) (node (lf 8486466157489772093634) (lf 963880277192015912) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726091) (lf 1004423674189283364) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033271307) (lf 3342675) (lf 7453250307880231714852) (lf 5033271307)) (node (lf 90068884532267569981440010) (lf 963849490866470928) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893197967) (lf 1135043453861691436) (lf 13893197967) (lf 13893197967)) (node (lf 8255332403) (lf 1004411580903374904) (lf 8255332403) (lf 8255332403))) (node (node (lf 10805715081) (lf 89619861962768) (lf 7748434245155675324458) (lf 10805715081)) (node (lf 101716973740181) (lf 102264782553146) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696388745191374874) (lf 1117002666804346952) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8255135803) (lf 7231790284410349322248) (lf 8255135803) (lf 8255135803))) (node (node (lf 828746454143238280) (lf 13086851116) (lf 990893079266000952) (lf 828746454143238280)) (node (lf 11585104751532957843482) (lf 7896017197248293535772) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876069) (lf 1004392886252634124) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 8559955859918876213260) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 6789149498030877360148) (lf 13221601413)) (node (lf 417827) (lf 1117010368419266646) (lf 417827) (lf 417827)) (node (lf 13490512069) (lf 1117012562409111592) (lf 13490512069) (lf 13490512069)) (node (lf 110016382146554406048989228) (lf 1004418176765280294) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957921293) (lf 3195235) (lf 8707691955289546227748) (lf 24740957921293)) (node (lf 1433647) (lf 1080949682677350428) (lf 1433647) (lf 1433647)) (node (lf 50033618214931) (lf 7896107282434980642868) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990837) (lf 122608700555332) (lf 1990837) (lf 1990837))) (node (node (lf 12013723795) (lf 109962102767688) (lf 909820589123387434) (lf 12013723795)) (node (lf 12148056213) (lf 1135017067461705800) (lf 12148056213) (lf 12148056213)) (node (lf 6241869901) (lf 1135026961187029068) (lf 6241869901) (lf 6241869901)) (node (lf 1711436586065690716) (lf 747672310840082440) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 12550627467) (lf 981880387217866798) (lf 990899676335767620) (lf 12550627467)) (node (lf 16912957620) (lf 927827290380402716) (lf 16912957620) (lf 16912957620)) (node (lf 15369543845) (lf 1004423672578670604) (lf 15369543845) (lf 15369543845)) (node (lf 3178761) (lf 6789149493632830849036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 7453313349478921994260) (lf 13355786375)) (node (lf 1368103) (lf 1116976280136253456) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 981883680853491756) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194347) (lf 1004411579963850794) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3375473) (lf 8560199067492894195748) (lf 1171471)) (node (lf 16107552912) (lf 98966247473196) (lf 16107552912) (lf 16107552912)) (node (lf 1728709) (lf 837769591349788726) (lf 1728709) (lf 1728709)) (node (lf 7986667575) (lf 111063492919370) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 878304192388087836) (lf 7748515314347014651954) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1135026963066355802) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827023) (lf 1004379691844468744) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 7748461248061741924360) (lf 1056891) (lf 1056891))) (node (node (lf 121506572230805) (lf 100066497396790) (lf 1044946171204403274) (lf 121506572230805)) (node (lf 1597507) (lf 4295327784) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 891817739512496148) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 7305712370893166362636) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 8117459182130410602508) (lf 1597573)) (node (lf 1319063) (lf 13086851136) (lf 1319063) (lf 1319063)) (node (lf 47833655336967) (lf 100060658843688) (lf 47833655336967) (lf 47833655336967)) (node (lf 1117024664621465828) (lf 1004403882979688484) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 84122371432581) (lf 3457357) (lf 6272640672762163413028) (lf 84122371432581)) (node (lf 57727112241161) (lf 9150395787665754980368) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551661581) (lf 1117002666804314156) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194345) (lf 105015306551346) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035172900632860393480) (lf 3359103) (lf 8560118003799113007142) (lf 10035172900632860393480)) (node (lf 8929061901273753084066) (lf 1080962876816883764) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1108007568553853078) (lf 131948912148544) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712130793) (lf 6051162634893771505672) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429905047) (lf 138549404860456) (lf 7748515317645549535288) (lf 14429905047)) (node (lf 136901614280857) (lf 85767007600668) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876163) (lf 1004418174752014344) (lf 1876163) (lf 1876163)) (node (lf 1827007) (lf 8560280116893024223240) (lf 1827007) (lf 1827007)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 8707908114877520871436) (lf 1409392645)) (node (lf 4362346525) (lf 1135017070347386952) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 1135017065582231592) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 1062972118612672548) (lf 16846250187) (lf 16846250187))) (node (node (lf 10403029131) (lf 3359067) (lf 6789203550022498926628) (lf 10403029131)) (node (lf 837765199679471754) (lf 7896134284241535614992) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174932169) (lf 9298086850338686091310) (lf 16174932169) (lf 16174932169)) (node (lf 1990867) (lf 105015709204536) (lf 1990867) (lf 1990867))) (node (node (lf 1204243) (lf 107212853936156) (lf 8117396148228301717546) (lf 1204243)) (node (lf 99517816152213) (lf 113259898847296) (lf 99517816152213) (lf 99517816152213)) (node (lf 138003542139083) (lf 9150548940839411433544) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980598971) (lf 6272631650169745866760) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 131952334995500) (lf 8707854095871248138296) (lf 3959660571)) (node (lf 12550758555) (lf 819740899189112860) (lf 12550758555) (lf 12550758555)) (node (lf 7315693637) (lf 1004400582834143244) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 6567779557548658819084) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3359035) (lf 6789167512429386874900) (lf 7231862348606289805445)) (node (lf 1466531) (lf 1135026965952036954) (lf 1466531) (lf 1466531)) (node (lf 13490512009) (lf 1135043453861691432) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091627) (lf 1004423674323501094) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 80999653353768227677749252) (lf 3342691) (lf 882795692824231972) (lf 80999653353768227677749252)) (node (lf 11142328850567594819598) (lf 95667712540712) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470404365078690807826) (lf 981883680853688372) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2040037) (lf 1062957277017636932) (lf 2040037) (lf 2040037))) (node (node (lf 14161436819) (lf 117658684162134) (lf 8707809052178392956970) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 131951596798028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 9150548944137946316878) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072827) (lf 6789167505832317108232) (lf 2072827) (lf 2072827))) (node (node (lf 1286173) (lf 107214463828020) (lf 8707854102468317904964) (lf 1286173)) (node (lf 16912908444) (lf 1116978477548535836) (lf 16912908444) (lf 16912908444)) (node (lf 7986798631) (lf 860277698713649172) (lf 7986798631) (lf 7986798631)) (node (lf 3293449) (lf 8560036924712169029644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 8560117993903508357140) (lf 13355901063)) (node (lf 56628003266567) (lf 7379400270195359711248) (lf 56628003266567) (lf 56628003266567)) (node (lf 129207314800843) (lf 100059853537324) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 105014769680426) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3482023) (lf 1044925280483475492) (lf 5301723147)) (node (lf 32439284441139) (lf 10201169964) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832672917) (lf 1135007169977516086) (lf 14832672917) (lf 14832672917)) (node (lf 16712130743) (lf 1062972121162809418) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190661) (lf 89620667269148) (lf 8707746006181656166450) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 85764860084252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337443753328672) (lf 1004392885984198664) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1007679) (lf 8707691939896383438856) (lf 1007679) (lf 1007679))) (node (node (lf 10805813397) (lf 1116999922186387510) (lf 8707908148962381332554) (lf 10805813397)) (node (lf 680003) (lf 117653515894824) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 1004418175557320724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227925) (lf 7231952416195958210572) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3375389) (lf 8560117989505461846028) (lf 155653)) (node (lf 121506572181645) (lf 927843788759089210) (lf 1062977062656868440) (lf 121506572181645)) (node (lf 1613893) (lf 900815587817930792) (lf 1613893) (lf 1613893)) (node (lf 108807456308923179341512744) (lf 1044940126843371540) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 22541129293829) (lf 3227975) (lf 8560172037099036901396) (lf 22541129293829)) (node (lf 127005875364007) (lf 79169132494864) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576127045770) (lf 109955995140140) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1974385) (lf 1044957720505810986) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 3424633) (lf 7453250308979743342630) (lf 9731956871)) (node (lf 32439284424723) (lf 136349643374636) (lf 32439284424723) (lf 32439284424723)) (node (lf 48934106587207) (lf 102259682181178) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577650871) (lf 1062972121699680338) (lf 16577650871) (lf 16577650871))) (node (node (lf 6641530511650192507012) (lf 1116999920441557020) (lf 8117477217419641045042) (lf 6641530511650192507012)) (node (lf 35737953558569) (lf 85767007567900) (lf 35737953558569) (lf 35737953558569)) (node (lf 942181) (lf 860285394489851912) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 8707745983091911983112) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1204363) (lf 3162407) (lf 8117477196528920117260) (lf 1204363)) (node (lf 1269903) (lf 119859854393408) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 5100797992) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925227) (lf 909832139095752740) (lf 1925227) (lf 1925227))) (node (node (lf 900799099506311300) (lf 3490127) (lf 747687704002871332) (lf 900799099506311300)) (node (lf 10920940896786378440740) (lf 963849490866372624) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 61028197556295) (lf 131948912148524) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952553) (lf 1044957721042681906) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956877) (lf 3539327) (lf 8707773021182350671910) (lf 9731956877)) (node (lf 31339638579237) (lf 900819991233364022) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549304248486510664) (lf 1117010363385823296) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16712016057) (lf 7305541231908302716936) (lf 16712016057) (lf 16712016057))) (node (node (lf 88520954912905) (lf 100060054863916) (lf 891813887195267128) (lf 88520954912905)) (node (lf 136351858475160) (lf 1116978477548273692) (lf 136351858475160) (lf 136351858475160)) (node (lf 1892515) (lf 1044940126038065160) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 6272559594774731063308) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630814725) (lf 3309875) (lf 7231862348601457147924) (lf 4630814725)) (node (lf 10805813401) (lf 131952334995532) (lf 10805813401) (lf 10805813401)) (node (lf 57730333745223) (lf 138546787221544) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129722712109) (lf 860288695038050342) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11476885643) (lf 3408225) (lf 7231952429390097743908) (lf 11476885643)) (node (lf 24741897609229) (lf 85772107874332) (lf 24741897609229) (lf 24741897609229)) (node (lf 13826064528) (lf 900818886352961588) (lf 13826064528) (lf 13826064528)) (node (lf 16846315699) (lf 1062972119954849848) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422740499) (lf 107214464548916) (lf 7748515309948968140842) (lf 3422740499)) (node (lf 1515701) (lf 138548666662976) (lf 1515701) (lf 1515701)) (node (lf 138003407790235) (lf 963883575726948428) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846119099) (lf 738665111585325064) (lf 16846119099) (lf 16846119099))) (node (node (lf 85232590957988797898440714) (lf 819750800632234030) (lf 8707755023276515573828) (lf 85232590957988797898440714)) (node (lf 138001260044443) (lf 981870486714056732) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241477) (lf 891817738975625228) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 7748371178268217606156) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 7305712375291212873748) (lf 2617434119)) (node (lf 88255274414891845003001860) (lf 83572547747856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012041) (lf 95662612267052) (lf 15638012041) (lf 15638012041)) (node (lf 138554573168874) (lf 860285396771553322) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 86321394720901) (lf 3309929) (lf 891802892078989348) (lf 86321394720901)) (node (lf 16040452263) (lf 10201169960) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 8043744285419708792884) (lf 14430134419) (lf 14430134419)) (node (lf 2072757) (lf 122608834773062) (lf 2072757) (lf 2072757))) (node (node (lf 1243022086335799314) (lf 138551552573564) (lf 7305739413381651562546) (lf 1243022086335799314)) (node (lf 101717107859607) (lf 1135020365996589134) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353243) (lf 9298276023513268551766) (lf 16980353243) (lf 16980353243)) (node (lf 141304224653533) (lf 8707628889501600137224) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127537679366701088780) (lf 981891933230809140) (lf 1062958370959065158) (lf 85837127537679366701088780)) (node (lf 516143) (lf 9298122869240100470812) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 1004396185324437524) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 7453250294686092181516) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 548871) (lf 3522845) (lf 7748515293456293724172) (lf 548871)) (node (lf 270363) (lf 1116999922454822970) (lf 270363) (lf 270363)) (node (lf 11953940559313576148996) (lf 98961147199528) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 860278799299035172) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79791760605864921497911300) (lf 3162443) (lf 8560199058696801173524) (lf 79791760605864921497911300)) (node (lf 1035927981061849222) (lf 79169132527632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710789) (lf 131948912050220) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323242088) (lf 882803388063408178) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892706443) (lf 3219847) (lf 7748434242956652068902) (lf 13892706443)) (node (lf 92484965266054652776169490) (lf 819754098428919860) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 12618104419557713690646) (lf 963880277192015936) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 70926621024345) (lf 127558314950744) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10268893331) (lf 13086752808) (lf 990889780731117618) (lf 10268893331)) (node (lf 66524816023605) (lf 1134992876326158364) (lf 66524816023605) (lf 66524816023605)) (node (lf 843811) (lf 882810539452432392) (lf 843811) (lf 843811)) (node (lf 2056415) (lf 909801897425715208) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597587) (lf 3424553) (lf 8560235083095773691916) (lf 1597587)) (node (lf 1564823) (lf 136352529055808) (lf 1564823) (lf 1564823)) (node (lf 118210990497927) (lf 138546787123240) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 105014367027236) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 3227987) (lf 6789167521225479897124) (lf 1138699)) (node (lf 32438747488267) (lf 7896107262643771342864) (lf 32438747488267) (lf 32438747488267)) (node (lf 1504262753983447054) (lf 981897974504865836) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 7986896979) (lf 882810542673657912) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940489) (lf 878300893047848976) (lf 8707908129171172032550) (lf 9731940489)) (node (lf 1387139475112869924) (lf 1116992773347541046) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 67626072694859) (lf 1135043453861691456) (lf 67626072694859) (lf 67626072694859)) (node (lf 8389615707) (lf 8559919828922833928200) (lf 8389615707) (lf 8389615707))) (node (node (lf 6789122479188201341064) (lf 109962102112300) (lf 8117477220718175928376) (lf 6789122479188201341064)) (node (lf 67623924949035) (lf 810733699129049116) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990851) (lf 860268902083624972) (lf 1990851) (lf 1990851)) (node (lf 1056881) (lf 7305577262904345001996) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13221568645) (lf 3424565) (lf 8560027921910960783380) (lf 13221568645)) (node (lf 303139) (lf 1135020368882270286) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 981902372551442472) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792233005) (lf 1004411579695415334) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 3514795) (lf 828752497295687716) (lf 1155085)) (node (lf 1351104630041640972) (lf 85772108136476) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16107765904) (lf 981883680853590068) (lf 16107765904) (lf 16107765904)) (node (lf 16712097973) (lf 1004413780731969604) (lf 16712097973) (lf 16712097973))) (node (node (lf 10403094675) (lf 10939990080) (lf 8560181056392919564330) (lf 10403094675)) (node (lf 12148056213) (lf 981894680130830408) (lf 12148056213) (lf 12148056213)) (node (lf 9224371956933029609626) (lf 1080981565829988428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1711438235534573676) (lf 6789149491433807593480) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 14698127515) (lf 95668450983982) (lf 8560199085085080240196) (lf 14698127515)) (node (lf 16980074653) (lf 8043681221830785957916) (lf 16980074653) (lf 16980074653)) (node (lf 15906676901) (lf 1004418175020449804) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 8707601870102859120652) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 8707664924895688933396) (lf 9597689991)) (node (lf 125355399856260) (lf 83572548010000) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829174317131) (lf 900818886352863276) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584211023) (lf 882810541734133802) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571798154) (lf 3309933) (lf 7748542328248197529636) (lf 85771571798154)) (node (lf 1425552) (lf 131951596797992) (lf 1425552) (lf 1425552)) (node (lf 14832787653) (lf 9298140896832749518900) (lf 14832787653) (lf 14832787653)) (node (lf 8121147507) (lf 1062958376529264710) (lf 8121147507) (lf 8121147507))) (node (node (lf 86321931657363) (lf 783715955829489692) (lf 8707691962986127622194) (lf 86321931657363)) (node (lf 135801968418983) (lf 1135024764043100246) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553297944732) (lf 122607492390962) (lf 138553297944732) (lf 138553297944732)) (node (lf 2072813) (lf 7231952413996934955016) (lf 2072813) (lf 2072813))) (node (node (lf 10478164982626875768844) (lf 1135014320561684532) (lf 8560235117180634153034) (lf 10478164982626875768844)) (node (lf 1441187619047669792) (lf 98959536521256) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16577781927) (lf 1004403881905946644) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 8560054939110678544396) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 8707745985290935238668) (lf 1138821)) (node (lf 221199) (lf 109955995164736) (lf 221199) (lf 221199)) (node (lf 1026930679425286276) (lf 837769590141796392) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388489) (lf 860285396368900132) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 84122371432583) (lf 3342667) (lf 8560280123490093989908) (lf 84122371432583)) (node (lf 57727112241189) (lf 1116971880478507024) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 963880277192015916) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200706664) (lf 1004411580500721714) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 7453313359374526644262) (lf 7600842263877932630150)) (node (lf 102816485367955) (lf 927840489486008372) (lf 102816485367955) (lf 102816485367955)) (node (lf 1108007568553951430) (lf 113254932774976) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13872528070710259417144) (lf 1062972122370768988) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642899) (lf 117660831105064) (lf 8707908135768241799218) (lf 14429642899)) (node (lf 11511308765289750364200) (lf 837755296490553372) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1892581) (lf 909832137216704520) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 990866690986934280) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 1062926485121859596) (lf 1409359877)) (node (lf 8191210140627507527822) (lf 963880284506996808) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7896134315035445444742) (lf 981894675969933352) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726059) (lf 1044940127917113380) (lf 15906726059) (lf 15906726059))) (node (node (lf 2885902347) (lf 3424599) (lf 765702102512386084) (lf 2885902347)) (node (lf 102816082649227) (lf 981863889644388368) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714439) (lf 6715425586424339398702) (lf 16040714439) (lf 16040714439)) (node (lf 7718199347) (lf 1004413779926663224) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715081) (lf 107212048007184) (lf 7231952432688632627242) (lf 10805715081)) (node (lf 12416622771) (lf 963872585039921210) (lf 12416622771) (lf 12416622771)) (node (lf 12765696388745191309338) (lf 1135017065582264392) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16980599027) (lf 7305577260705321746440) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635278472) (lf 113260637044780) (lf 1044936275599753272) (lf 828750302635278472)) (node (lf 12550824107) (lf 9150395794262824747036) (lf 12550824107) (lf 12550824107)) (node (lf 7315726437) (lf 860278797688422412) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 8707529812508821061644) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074183301) (lf 3473719) (lf 8560036929110215540756) (lf 11074183301)) (node (lf 1351843) (lf 1135024766928781398) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 1135026961187029032) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623630434348) (lf 105014501244966) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 42333143965709) (lf 3228003) (lf 7305793448880598712356) (lf 42333143965709)) (node (lf 25841409253391) (lf 1116978479696379932) (lf 25841409253391) (lf 25841409253391)) (node (lf 63227757748243) (lf 9150485879449511854132) (lf 63227757748243) (lf 63227757748243)) (node (lf 16980582629) (lf 1004423676336767044) (lf 16980582629) (lf 16980582629))) (node (node (lf 14161207443) (lf 10939990092) (lf 8117477213021594533930) (lf 14161207443)) (node (lf 1499191) (lf 113259898847308) (lf 1499191) (lf 1499191)) (node (lf 8389369947) (lf 1135043453861691468) (lf 8389369947) (lf 8389369947)) (node (lf 1711438235534458972) (lf 8117315064743311228936) (lf 1711438235534458972) (lf 1711438235534458972))) (node (node (lf 14698111115) (lf 1116988376039227438) (lf 1044942872669519940) (lf 14698111115)) (node (lf 138550948823196) (lf 963856087936237596) (lf 138550948823196) (lf 138550948823196)) (node (lf 1892455) (lf 1044940126306500620) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 7231871351402665394188) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 7748461254658811691028) (lf 11208351879)) (node (lf 30239724216359) (lf 702640709391581200) (lf 30239724216359) (lf 30239724216359)) (node (lf 50033081278475) (lf 1116991671687872556) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194343) (lf 909832139498405930) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973579) (lf 3408241) (lf 8707773020082839044132) (lf 1140973579)) (node (lf 16107552912) (lf 100065759117356) (lf 16107552912) (lf 16107552912)) (node (lf 14161584277) (lf 900819985864589366) (lf 14161584277) (lf 14161584277)) (node (lf 16712130803) (lf 122609103208522) (lf 16712130803) (lf 16712130803))) (node (node (lf 86321931657349) (lf 89620667170844) (lf 882803389405626418) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 1117024659184746608) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241853473) (lf 860268901815189512) (lf 6241853473) (lf 6241853473)) (node (lf 1056879) (lf 828737104132898824) (lf 1056879) (lf 1056879))) (node (node (lf 10537361549) (lf 107214598144054) (lf 1062960569982320714) (lf 10537361549)) (node (lf 565315) (lf 109955994976296) (lf 565315) (lf 565315)) (node (lf 66527500754985) (lf 1004411578487455764) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424531) (lf 7748434228663000907788) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 8560181039900245147660) (lf 1138823)) (node (lf 1319055) (lf 113260637044800) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 1116992771199516712) (lf 47834057990151) (lf 47834057990151)) (node (lf 1080992019110461640) (lf 882810541331480612) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110511187370117) (lf 3359055) (lf 6789149506826970382372) (lf 110511187370117)) (node (lf 31338833158153) (lf 819734301314039824) (lf 31338833158153) (lf 31338833158153)) (node (lf 59929625468941) (lf 1135017065582231596) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974511) (lf 122607492595762) (lf 1974511) (lf 1974511))) (node (node (lf 1224988445433233416) (lf 3383707) (lf 8707691956389057855526) (lf 1224988445433233416)) (node (lf 8929043885775664726162) (lf 1116991673835913268) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 136347495530560) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130745) (lf 6124949611188743929864) (lf 16712130745) (lf 16712130745))) (node (node (lf 7896026202252887867526) (lf 138551552344104) (lf 882806687940509752) (lf 7896026202252887867526)) (node (lf 101717040857240) (lf 927827290380140572) (lf 101717040857240) (lf 101717040857240)) (node (lf 1876131) (lf 105012487979016) (lf 1876131) (lf 1876131)) (node (lf 9445859000902036996286) (lf 8707854069482969071624) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483134469) (lf 3457327) (lf 6125057704176870785044) (lf 2483134469)) (node (lf 270365) (lf 113260637044812) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 113254932774952) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 860280998456541222) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 3391835) (lf 7231925407792333471780) (lf 11476770955)) (node (lf 1053944579064422562) (lf 8043744265628499492880) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 13893181585) (lf 6863008549512073887796) (lf 13893181585) (lf 13893181585)) (node (lf 1990835) (lf 122607895248952) (lf 1990835) (lf 1990835))) (node (node (lf 1543675923) (lf 10939990060) (lf 8560118005998136262698) (lf 1543675923)) (node (lf 12148170917) (lf 117657945423936) (lf 12148170917) (lf 12148170917)) (node (lf 121510733373595) (lf 9298122893429356281928) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 6789140484234552836104) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 136350381572140) (lf 8707908139066776682552) (lf 6107144219)) (node (lf 16845856939) (lf 9150404801462079504412) (lf 16845856939) (lf 16845856939)) (node (lf 7315693605) (lf 860288693293219852) (lf 7315693605) (lf 7315693605)) (node (lf 3187075) (lf 6789140486433576091660) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3391803) (lf 7453250299084138692628) (lf 1105927)) (node (lf 1351717) (lf 1135039058432458864) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 810743593928343596) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091621) (lf 1044940128051331110) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000833945388945089052676) (lf 3178857) (lf 8117450188125295378468) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 98966247473192) (lf 11745452199) (lf 11745452199)) (node (lf 12470512451469747699730) (lf 1116991671688069172) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16711983285) (lf 1062972120760156228) (lf 16711983285) (lf 16711983285))) (node (node (lf 7748434236364146507923) (lf 117660831645782) (lf 1062942977796276266) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 136349643374668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369933) (lf 9298140911126400680014) (lf 8389369933) (lf 8389369933)) (node (lf 139105067180253) (lf 7231889363602151653384) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237069845) (lf 900827139937992756) (lf 8707908145663846449220) (lf 51129237069845)) (node (lf 1564735) (lf 1134992876326453276) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 1004392886789505044) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 8707610877302113878028) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 8707691946493453205524) (lf 13356032135)) (node (lf 88859811120685952419553314) (lf 702640711807500304) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120410416439435) (lf 900819985864507436) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 122606955724842) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154239495) (lf 3506545) (lf 1062939679261392932) (lf 3154239495)) (node (lf 30240126951443) (lf 113259898847276) (lf 30240126951443) (lf 30240126951443)) (node (lf 1810581) (lf 9150485880549023481910) (lf 1810581) (lf 1810581)) (node (lf 16577880279) (lf 115461539430482) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876933) (lf 85767007789084) (lf 7453376416366379712562) (lf 10268876933)) (node (lf 1515577) (lf 810733698323644444) (lf 1515577) (lf 1515577)) (node (lf 193522637176864) (lf 860278797419986952) (lf 193522637176864) (lf 193522637176864)) (node (lf 14093889000144529899582) (lf 7305793433487435923464) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 121506840682645) (lf 1135014320695902262) (lf 8560280157574954451026) (lf 121506840682645)) (node (lf 1614019) (lf 119852807585832) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 105013293285396) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 7305739392490930634764) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 90119) (lf 3391773) (lf 8707691942095406694412) (lf 90119)) (node (lf 14832345237) (lf 963872585778118714) (lf 8707908158857985982556) (lf 14832345237)) (node (lf 11953940561512800755778) (lf 819754091852234792) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 108807751456828358694338600) (lf 1044957719029415956) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 40134926016521) (lf 3260743) (lf 8707745989688981749780) (lf 40134926016521)) (node (lf 819750800901554310) (lf 900799095143464976) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053962173196812426) (lf 5100797996) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129856946281) (lf 1062972119015325738) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 3449251) (lf 8560054953404329705510) (lf 11745239183)) (node (lf 63225878470707) (lf 138548666662956) (lf 63225878470707) (lf 63225878470707)) (node (lf 48934106587159) (lf 963872580610555962) (lf 48934106587159) (lf 48934106587159)) (node (lf 9150697582724241866934) (lf 120959097602136) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 1135014318951071772) (lf 945853784188928050) (lf 1237015)) (node (lf 66524816023607) (lf 963856087935942684) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 1004400582565707784) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 891787498916200456) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1335435) (lf 3211559) (lf 8560199054298754662412) (lf 1335435)) (node (lf 1564827) (lf 131952334995520) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 117653516058664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 1004413778584485924) (lf 7315742795) (lf 7315742795))) (node (node (lf 900803497552822404) (lf 3539279) (lf 8117315080136474017828) (lf 900803497552822404)) (node (lf 10920940896786378440712) (lf 981863889644290064) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 43435743043599) (lf 136347495530540) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974505) (lf 1062954527366152242) (lf 1974505) (lf 1974505))) (node (node (lf 9731956873) (lf 107214463729699) (lf 1044926379995103270) (lf 9731956873)) (node (lf 31339638579221) (lf 100065759297590) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 1135024762163740736) (lf 1794139) (lf 1794139)) (node (lf 141303956185273) (lf 7453115184498247565320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715631349909) (lf 102259078152236) (lf 8560181064089500958776) (lf 101715631349909)) (node (lf 136351858458776) (lf 1134992876326191132) (lf 136351858458776) (lf 136351858458776)) (node (lf 1990891) (lf 1044957718224109576) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 6567707499954620760076) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9463472261) (lf 3326259) (lf 7305649324896429572116) (lf 9463472261)) (node (lf 10805813393) (lf 131954482479180) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 963883575726948392) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930637) (lf 1004403883113906214) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624369291) (lf 3440993) (lf 7305739405685070168100) (lf 13624369291)) (node (lf 59926403964965) (lf 819740904289386524) (lf 59926403964965) (lf 59926403964965)) (node (lf 131955221397648) (lf 98961147297844) (lf 131955221397648) (lf 131955221397648)) (node (lf 16309182643) (lf 891820491177246788) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 107214598766646) (lf 8560172049193664806954) (lf 5570453523)) (node (lf 101716973625493) (lf 109961363947592) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675210) (lf 981897974504865868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 8117306057544056471560) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 837765199141748782) (lf 7748542345840383574084) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 1116978477548437532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638241445) (lf 1004411577950584844) (lf 15638241445) (lf 15638241445)) (node (lf 3285391) (lf 738667310608580620) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 7748434233061047418900) (lf 4764917767)) (node (lf 88255274414894044026257412) (lf 810731505474502672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044945627757707400) (lf 819754091852234796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 138554371817700) (lf 1004400584847409194) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 702640716170477700) (lf 3342697) (lf 8117459195324550135844) (lf 702640716170477700)) (node (lf 131403384971407) (lf 113259898847272) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309248211) (lf 9150548929844295155764) (lf 16309248211) (lf 16309248211)) (node (lf 1876149) (lf 1004423676470984774) (lf 1876149) (lf 1876149))) (node (node (lf 1243022085866012676) (lf 89620666974236) (lf 7453313365971596410930) (lf 1243022085866012676)) (node (lf 135802102669479) (lf 981902376712224854) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 122605479125012) (lf 14832853149) (lf 14832853149)) (node (lf 17249050861) (lf 6789203534629336137736) (lf 17249050861) (lf 17249050861))) (node (node (lf 10478164982626875818004) (lf 1080971125033140276) (lf 8560280150977884684358) (lf 10478164982626875818004)) (node (lf 1564859) (lf 9298140883638609985564) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 860285395295158292) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 7748398199865981878284) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3359007) (lf 882782498684698636) (lf 155659)) (node (lf 270359) (lf 1135014320964337722) (lf 270359) (lf 270359)) (node (lf 11953940561512599404548) (lf 963869282075574312) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789404873) (lf 1004393987374891044) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9740205152082650513412) (lf 3244363) (lf 8707773011286746021908) (lf 9740205152082650513412)) (node (lf 8486322024707295297670) (lf 900799095143497744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 136347495432236) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171752) (lf 882810542271004722) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11745222791) (lf 3375485) (lf 8707664934791293583398) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 98966247571508) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 981894675969933376) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926621024313) (lf 129755190755416) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10268893319) (lf 109962102112296) (lf 1062947375842787378) (lf 10268893319)) (node (lf 66524279119913) (lf 783712100156801052) (lf 66524279119913) (lf 66524279119913)) (node (lf 942187) (lf 1004410478170505224) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 8117477194329896861704) (lf 2056383) (lf 2056383)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 8707809035685718540300) (lf 7158066364012550996100)) (node (lf 1826967) (lf 138551552344128) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 109956263641128) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 122606553071652) (lf 16040960235) (lf 16040960235))) (node (node (lf 1812045835) (lf 3277139) (lf 7231889378995314442276) (lf 1812045835)) (node (lf 90068884478223274941366282) (lf 9150485859658302554128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 1117010363385823276) (lf 13893198023) (lf 13893198023)) (node (lf 7986896947) (lf 1004410481391730744) (lf 7986896947) (lf 7986896947))) (node (node (lf 10805715085) (lf 89619861864464) (lf 7231925411090868355114) (lf 10805715085)) (node (lf 1387139475112869908) (lf 1135007171857055798) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 50033349713947) (lf 963880277192048712) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 8707493781512778776584) (lf 8389615675) (lf 8389615675))) (node (node (lf 720660063086346376) (lf 109964249595948) (lf 8560199078488010473528) (lf 720660063086346376)) (node (lf 11585104751532957909034) (lf 7379508363183486566428) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990819) (lf 1004384090159480844) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 7453151215494289850380) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 8707601874500905631764) (lf 10000375941)) (node (lf 319523) (lf 981902379597906006) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 1117010363385823272) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630988) (lf 1004413778718703654) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 15944059559947) (lf 3539297) (lf 8117396144929766834212) (lf 15944059559947)) (node (lf 1351139264859291684) (lf 963856092365504540) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1728595) (lf 1116991671687970868) (lf 1728595) (lf 1728595)) (node (lf 2072819) (lf 945863686705791044) (lf 2072819) (lf 2072819))) (node (node (lf 12013707411) (lf 13087473728) (lf 8707755008982864412714) (lf 12013707411)) (node (lf 1482917) (lf 1080973871933161544) (lf 1482917) (lf 1482917)) (node (lf 9224371956382669815962) (lf 1117010363385823308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1711438235534573660) (lf 7231871349203642138632) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 12550627475) (lf 107214061273134) (lf 8707773037675025088580) (lf 12550627475)) (node (lf 16980025501) (lf 9150485866255372320796) (lf 16980025501) (lf 16980025501)) (node (lf 1876165) (lf 105012756414476) (lf 1876165) (lf 1876165)) (node (lf 3350935) (lf 6272640659568023879692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 7231952420594004721684) (lf 10134560903)) (node (lf 1026919682161262724) (lf 963853892805378064) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 43435877294091) (lf 98961147199532) (lf 43435877294091) (lf 43435877294091)) (node (lf 7584210991) (lf 1004410480452206634) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771370446980) (lf 3342701) (lf 909817290588504100) (lf 85771370446980)) (node (lf 1966254) (lf 136349643374632) (lf 1966254) (lf 1966254)) (node (lf 1810643) (lf 9150666023434607001652) (lf 1810643) (lf 1810643)) (node (lf 8121147479) (lf 1062972120894373958) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516071190675) (lf 878300893853155356) (lf 7305793456577180106802) (lf 99516071190675)) (node (lf 135801968418967) (lf 1080983767537811546) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827035) (lf 122609640030271) (lf 1827035) (lf 1827035)) (node (lf 2072797) (lf 7305739390291907379208) (lf 2072797) (lf 2072797))) (node (node (lf 86322065875085) (lf 837769597188259894) (lf 8707809069770579001418) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 100059182366760) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 882810540257738772) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 6789203536828359393292) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 7453376395475658784780) (lf 1204357)) (node (lf 10551816850932691550222) (lf 109964249595968) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1630279) (lf 100059853537320) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 1004400584444756004) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 110510650499207) (lf 3375437) (lf 8707854076080038838292) (lf 110510650499207)) (node (lf 31338833174537) (lf 6715425569931664982032) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625468997) (lf 981894675969933356) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194349) (lf 1004413779524010034) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187857) (lf 3506557) (lf 828753596807315494) (lf 1187857)) (node (lf 102816619585683) (lf 963869286505037876) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 117653516156992) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 13872528070710259286072) (lf 1062977068226936936) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 12282159239) (lf 131952334995496) (lf 7305793459875714990136) (lf 12282159239)) (node (lf 101717107974297) (lf 85766202294300) (lf 101717107974297) (lf 101717107974297)) (node (lf 1925349) (lf 1004413776705437704) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 1044909887320686600) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 8560280119092047478796) (lf 2483101701)) (node (lf 1318945) (lf 1080973872671359048) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 1080973869248479272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 1044957720103157796) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 3277145) (lf 8117333094534983532580) (lf 5033517067)) (node (lf 129205167055019) (lf 1116971880478769168) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893165199) (lf 9150395804158429397038) (lf 13893165199) (lf 13893165199)) (node (lf 2023667) (lf 945860937456959544) (lf 2023667) (lf 2023667))) (node (node (lf 1187977) (lf 963877532305375248) (lf 7453313361573549899818) (lf 1187977)) (node (lf 12148170901) (lf 109961363914816) (lf 12148170901) (lf 12148170901)) (node (lf 121510733439179) (lf 7896134315027861192776) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599019) (lf 8559955857719852957704) (lf 16980599019) (lf 16980599019))) (node (node (lf 828750302635262088) (lf 117658683621420) (lf 1062950674377670712) (lf 828750302635262088)) (node (lf 12550824091) (lf 819740898383806492) (lf 12550824091) (lf 12550824091)) (node (lf 7047258181) (lf 1004393985764278284) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 6125057699778824273932) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 8707610881700160389140) (lf 13221666949)) (node (lf 1368227) (lf 1080983768276009050) (lf 1368227) (lf 1368227)) (node (lf 110514274869385) (lf 1117024657037197352) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824868412175078228012) (lf 122606687289382) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217707533) (lf 3260771) (lf 7453367401470543560740) (lf 42334217707533)) (node (lf 61026049810471) (lf 1134992878205894684) (lf 61026049810471) (lf 61026049810471)) (node (lf 63228026183699) (lf 9298059832039456702516) (lf 63228026183699) (lf 63228026183699)) (node (lf 2072825) (lf 1044942878508122180) (lf 2072825) (lf 2072825))) (node (node (lf 12013756563) (lf 13087473740) (lf 8560199070791429079082) (lf 12013756563)) (node (lf 31339772796967) (lf 117657945423948) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869853) (lf 8043744299713359953998) (lf 6241869853) (lf 6241869853)) (node (lf 16980599021) (lf 8560036922513145774088) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698373275) (lf 1135002774548742190) (lf 1062957271447437380) (lf 14698373275)) (node (lf 16912957596) (lf 981870486714155036) (lf 16912957596) (lf 16912957596)) (node (lf 7047274567) (lf 1044957718492545036) (lf 7047274567) (lf 7047274567)) (node (lf 3227913) (lf 7453232280287582666764) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 828743701202665492) (lf 13355835527)) (node (lf 25841275035655) (lf 702640709660016656) (lf 25841275035655) (lf 25841275035655)) (node (lf 99740291179273090748661770) (lf 1135006070465789996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 1004413778987139114) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3441009) (lf 8117513238520078680100) (lf 3154255887)) (node (lf 1966224) (lf 10201071660) (lf 1966224) (lf 1966224)) (node (lf 1728661) (lf 100060658925622) (lf 1728661) (lf 1728661)) (node (lf 16712130791) (lf 1004423676739420234) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339658901) (lf 107212853215260) (lf 8117450195821876772914) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 1135039057694261360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193522637176920) (lf 1004384089891045384) (lf 193522637176920) (lf 193522637176920)) (node (lf 1007735) (lf 8117396129536604045320) (lf 1007735) (lf 1007735))) (node (node (lf 14832345243) (lf 963877534855512118) (lf 8560280153176907939914) (lf 14832345243)) (node (lf 581699) (lf 5100634152) (lf 581699) (lf 581699)) (node (lf 66528037642341) (lf 909832138022010900) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 801717705391882252) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 8707754992490189996044) (lf 1204359)) (node (lf 1564833) (lf 113262784528448) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768226848834) (lf 1135007169977434152) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117020816129425608) (lf 1004410480049553444) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 110511187435657) (lf 3408207) (lf 7231871364596804927524) (lf 110511187435657)) (node (lf 57728185999397) (lf 9150404794865009737744) (lf 57728185999397) (lf 57728185999397)) (node (lf 12249052438445024641036) (lf 113254932774956) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175177961) (lf 990896933328093234) (lf 16175177961) (lf 16175177961))) (node (node (lf 1224996691971784716) (lf 3408255) (lf 7453367402570055188518) (lf 1224996691971784716)) (node (lf 8929061900174174208146) (lf 1135006072345428020) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973401673) (lf 138546787221568) (lf 5973401673) (lf 5973401673)) (node (lf 136905775456441) (lf 6272523563778688778248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84122774184073) (lf 98960543219756) (lf 8117450199120411656248) (lf 84122774184073)) (node (lf 136351858475188) (lf 963856087935975452) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925351) (lf 122604674023432) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 8707908112678497615880) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630618117) (lf 3506479) (lf 6272631656766815633428) (lf 4630618117)) (node (lf 4362346513) (lf 113262784528460) (lf 4362346513) (lf 4362346513)) (node (lf 48933166964805) (lf 117653516156968) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772246187) (lf 1004396186532397094) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3490139) (lf 7305712384087305895972) (lf 13624254603)) (node (lf 1053937981793255562) (lf 9150566924451595370512) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16174932113) (lf 819754092523339828) (lf 16174932113) (lf 16174932113)) (node (lf 16577880275) (lf 1004423675531460664) (lf 16577880275) (lf 16577880275))) (node (node (lf 1812111379) (lf 13087473708) (lf 8707691958588081111082) (lf 1812111379)) (node (lf 12148170901) (lf 119856968712256) (lf 12148170901) (lf 12148170901)) (node (lf 138003542139035) (lf 9150566955237920948296) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 7231862342004387381256) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 136352529055788) (lf 7453376426261984362564) (lf 3959644179)) (node (lf 16845856923) (lf 900805692213428252) (lf 16845856923) (lf 16845856923)) (node (lf 6778560549) (lf 1004403881369075724) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 7231862344203410636812) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 8707628896098669903892) (lf 2617319431)) (node (lf 29140078370853) (lf 1135039060579942512) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638012101) (lf 819750793317302316) (lf 15638012101) (lf 15638012101)) (node (lf 1135039063399416036) (lf 1044957720237375526) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 8560172045895129923620) (lf 81000834017446539126980612)) (node (lf 11745452175) (lf 100065759117352) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 1135006070465986612) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2039989) (lf 909835989198389318) (lf 2039989) (lf 2039989))) (node (node (lf 1220629) (lf 119859854901338) (lf 8707854088174666743850) (lf 1220629)) (node (lf 101717107957927) (lf 138548666662988) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241755165) (lf 8855419057754612645974) (lf 6241755165) (lf 6241755165)) (node (lf 16980599021) (lf 7305676339897124077576) (lf 16980599021) (lf 16980599021))) (node (node (lf 18143888187405) (lf 107214463926324) (lf 8560199086184591867974) (lf 18143888187405)) (node (lf 532543) (lf 7896134290838605381660) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 860278798225293332) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 6789167508031340363788) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 7305793440084505690132) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 9150287701274697891856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768011) (lf 100060658843692) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911055) (lf 990896932791222314) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301723143) (lf 3539313) (lf 8560280132286187012132) (lf 5301723143)) (node (lf 63225610018867) (lf 117657945423916) (lf 63225610018867) (lf 63225610018867)) (node (lf 1613973) (lf 1116992771199696950) (lf 1613973) (lf 1613973)) (node (lf 16577880247) (lf 122609640079442) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147957909) (lf 963877533110681628) (lf 7748524321546269409330) (lf 12147957909)) (node (lf 35737953558581) (lf 819740897712603164) (lf 35737953558581) (lf 35737953558581)) (node (lf 193522637144096) (lf 1004393985495842824) (lf 193522637144096) (lf 193522637144096)) (node (lf 2105595) (lf 7453367386077380771848) (lf 2105595) (lf 2105595))) (node (node (lf 10805813389) (lf 102265520652346) (lf 8707908153360427843666) (lf 10805813389)) (node (lf 1630403) (lf 131948911886376) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 122605479329812) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293461) (lf 7453313345080875483148) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p38110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ffe46087fe84d3014413452f184b6063c0a9828d0b420c72977c05104e14bb62e4876d0dd14bae43f880190ca2002974c05904d91d1e2cf85a10e8d33e62f78cf8a5cf155457552e58f421cb4323855925c71d4434892e19222244c47a43f18f460f7c12183f0a5bf1e941f752d18f5a15f21a9c25506a64b4296ec5bd0c520944058927f055e48ec40c52db90821fda96cd2bb0f661e7296bc3ff0ae615c421d471f8e3e1c9c3ce52d585d2030c0898484a5a702dc157484192162102968c05504dd06de0db829d052e427a0dbd111052643120d9c1b3043606da967c15b09d50d6e1f1835aa59b00e4205808b25971f5443b520987be4822964c03908150a2e12b807d05ca0a2a963c35f19f14b1605f8482a58707340e48482a583219c41dc91d107507962be81e5257f2314403c913100d4af60c981b491e71eb433684ad0d2623cc44e52bb8e6e1cd42d840f18aae328a076c0ed002a03c295cc25705154ade05f848499f3095c67c52b58b861c9430d52b3842a047a958c1bd0a694abe05f848689cf1cf4273854aa55b17043198662a557090c90492a98afa4a9e43788cb919a232a952c5c72547014413652a1809e052c017529f8e66070c1d8529d87ce1d0c94dc6730f394a662b783e70e8a1e7294bc05708294a56363815b06394a4e2dc8264a52317740348424a4e70234486c81b0fab24343ea4133826649ca947c13101d54a3608b82f0a5171cec3ce52898f962072943c2a1241d4a164408874a5071dc4332440787ea101a940c59b0b2a116c21b527f849a00f41658266a4fb189c329527b808e053293cc3f5081d49c631482c90ca549ae09b82f6a4d309140d8523981ce07bc0fc8234a2d7102c475c657111b21e43e5c90111d51ef634282f0829b04ac07541338b9246dc93c87bd0f96174486685cf233a011412685c9236e16cc2ce859b0b2a3aec75e814d04ce483c19182950542445c7ba8071111a0a34145913905c648e483b832922d60dac935802f02ae08d40999268a4d718a41fa85b30b3a166400b8047063e40041d4849b01620ac4205882fa4d620ba934c59d0b3600bc05083170362499e12283d0a47316742cd8049005e052c0d28133014105363e585d1219a173c8ce8045049a17248db85b30b3a166c2cb8ebb1d7a0b2c163900122720afc16082dd05be0ed488b916b052a0994191832920ee013c101814d01ce4884124812b03691ef63e585d1219a173c8ce804507ea09342e491b70b6616742cd85970b2a10f4220844f24f646947ba907700e610dc25184af2356123493c87bd22722234132832905820ed48b5488d8b3a165414a92688f7b189c05b82c708ee483c44685fd0f7a23a432947cb8ba243342e7919d008a0fd42e491b70b6649f43e5840b087a49c23e5c5d1219a17248db9267015a00742e7919d008a09342d9859d0b2a21d443e87bd0f9620bc410920f052a445c14582dd05a648e489c527d891a126c8d580bf200149ee2e7919d0b8646d42ce859b0b2a3aec75e843d0882113c8d28f7500e610dc02484b7005e052c0d28135014549e641087cb10fa174486685cf233a01141fa85b324f246ac246840ea4f3174486685cf233a01141fa85c3236a16cc2cd8595081a10f4220844f234a3dd42578073086d49de158882f0f7a21d420752758e0a066c1bb5271a4e249ce2e191b4a4e3007400a844f1eea49be09b80a4a4c702ec931526da41e17f4329526b921621d2934d11705ba0a2a933c2c7059644e405e9000a4cb2234485881884c700fc12882c50b7e098a931c01d002a02e409680a324c306940cf8234a4bf1c140cd8518a4bb03e432b86530f421d3c090891112261faa92dc81f0ffb23c43fe5259842e22f44898810a4af1c6c390879ca4ab014c20a52538e72152a928c5c704d502ae05e80e6815302ac00980a8a497100492546598bca0d9403c828c8cab19642c18654a49f493c0d38184a49f052c11a81a10309493631384910cad492e31f80c90909492605e82dd057d05360c28025029604bc073414b829a052c11a52478a261c1a90cc5730d0612e2415c25b067e48623e7c7cf10554916414888991822222921c2dd05e148ce919882e91e72474479524192162232440c7bd110148fe440890b11b9226e47d889aa47b18a431390b2a477242c41752398c520aba457c19304691f1e3e388ae91bf175c21147c18f82237a917c5c5245d220e3e08882868f09541a382689087171c1364827904e24344215237912620ca91ac88d2467242c4745231921a209a917c3fd08be1052916c6a70c3948ae12a8268a4530ff4229841491271f2c449426d84aa09b2412c90b1049489e12a8270a44b048c911c8c90fdf23ec3f74669848e03941054199832a066401746658cd2165c3325221831e0634017521f8e7207342a5521d81ee048267cc07d051930761ef83f086670ccc0a7831c982f305c1c6837f0716307260bcc1719f20e046154c1787060e3c60b521ba43648741c18b22a43b2d0c90dc38d06fe2cb290cc14f0d7a0c7290bd217233e123c8d65217892612648cc5215848a06440da5213839207342435211a42246c424d9198a423125424791a29f0f1104227844b1f0d483e1268262a41b1e1c3c2807500f208d2204c3f50811482e90590350932480a905c49b092e40c2904c24307dd) (ReplayFast.packedGroup 6 0x4b52491c5512619248612b9338923f00d40b3491d87be4aaa48dc49525fd244e24d92fc922300e4987490b8e6e4a6a483d347265524060c892f091f70f7c96f440f87ea103a47cc2cb25b923c61fa92c891bf18b496948cd87ee237a460c24d25250f9612c9248861b094c1864261849a098216cc3e505b10ac612882b08567094415942af84a20aba45fc23f2439107e1fb841e884b0fdc212435d87c60d72140c24f050109f6127827c84ff093c13f42db87ca0b6a23bc3f908ed0d661f18358875f0f841d74265849a0992133c24d04cd0c46129831087df0f7c1f743ed87be0fb2205c3f5081521ce021840889bb0fec26e442187ee1082211c3f70845109e1fb842689b30fec26c44db87f6136a3e8c8730fa121c6439887090c721cc431485790e6215a3f9c8730fe5085e466821680d72334035480b919a202a452c8cd1149219646688be8fe323343f8401190ca0042411c86510451f9e43287e68fbb21943ee484790ca211a3e4c8c10f9122e646088b88fcb23043f248b1918222c246dc8fb11f1228e47d88a2907b23ec41e4149920e0522426c907109922d648388b491b3244c48848bd922622f244cc91311312176489885c9097244c4254837922620da468c91d11a11f3648e87cc9177247445d489d923a227242dc91d10b5213e48e884e916f23c445b485991e221620e2c9010389223e480888e8fc324043f048139216204a3ddc90b0f7522a648588a88efb24843be48d7924a1df246ac91f0ef9234e491877c91a3246c3be459391ae164a40bc8d50b2520564698592902723442c9480f91b6164a401c8d90b25085e40a82168feb204c10b47d1902e085a3e6c80f042d071640181c482931fd40a4406b8fa201aa008c7cd00211f263e480108f8b1f1400847c38f8600423dfc7bf00211eee3dd8010a71f08f42be88c512262444397874e87630f841d843b387c20eca23cc3f908f1137e1fd84dea6d709649b5535d84864d72929c56f24a54c9612b9324a60315c4980533384b24cca963c5ef258d09a612a8268a71b0904968538b8f62482297cc62d25f14b0e20092c2a58b100496252cf8d8e4b3a957c401255d49fe2de927ea50301cc940529f87c24a7a928c25524a14ade20092b6a5230fdc948529787fa4a5a92ac3fd24a9139e2b784e6a43f15a490f434780aa0d1a174c3eb05d109ae12a826a897315cc25c42bb84b20aea15fc259057d0af612c82bc882b0ff420a45478ade151a244c4010911120e200848289031004240433384b60cca1bac3e906e90de61f4837886f70fa41bd43c787ce0f1a146c25705190a2612b8288851f095c14742c184b20b0218cc25b06310c7612d831c89d7100c275428784ae0a1a21cc3ff087114762b8851c8a3715c428d45198ae214621b9c3e906e50dde1f483768643096c190431b84b60c6a18fc25b063d0b0e12c82c288770ffc21d443787fe10da219c3ff086510d61ff8434890b100424244878802121a28ac5710a29145e2b885168a9f15bc2a7454b8ade152a2a4c56f0a9115362b7854ca4271004909536587fe4d929afc39926bd4e262e692a2a62b096498a53878ba20d4a137c25504dd497e2b8925ea52b096c94a527587d249d29c2c053245d196612b8658a707170c374537d861e4b6c0b44cc1830e06440c9937d19814e0667c828d0bca119a9bfc55d19b94df667386f306b94dee0bc81ae851717bc14548119022085a9bcc04308194dde0b49375a5d610329b9c14326794dc62e1861b26df1684374482d920e20b2429c90710a54db603a8234a6d70b7c06082bea6d3196c32e85b0a6cf01c403e8466a6cb01f42f7843aa6c7043c085802e881b0fd420653618036166c136535f87d21bec0c88376a6bb1ec42bd535b83264cea9acc25500964c949abc59504d94d5611d81bb03cd4d4e11e88cf03ce2036439880ca66b090c99a5351813e09240d6534f8bca187a9a6c6750ce616c29a5c3e903220dca9a4c8c7120b241c4825347a68e2b841c38adea68f0e241c88b22a68b179430d534380e20124050534185ca1a6c177533f8ba64ba299ec3f50086059c975840ca67715c4380842b0a354ce62b88cf9264a1c0428d53378f6a4a6c99185b0a66b1ec42bd92a718394cce200863f0b6102ae02780aaa663086411181aca65f012c03880a0a65b18a40588593055e236c41ac86510694cae5968aef070a2d0a994d32326494c9e00f80a0a64b01c414653238bda17a43ce430f84a60c3a990c24503594a6e3da929aa63f1734136531d8bae0184303931b811e23943edc8c10fb54c6612481b4a62f095c2f28288a62b18fc06482c0a6271e7c3a7427184aa174419e8270a6134c248ea53118b6e181a985c6810cfa16c28f1c5050a49475612880b105612aae5558bc901a6324a8e0d1e323aa11248e05277859249da8f1c44f0886478a808d30b261a40442469038a61b4c2c986848b20294c3e22785b708194c36248930ba052409424b900aa61348ec3ef521ba4362c745868387161d4c1e02a8184a60b1e243bf8728a6071e843a753018326146297fc493091e476a97ec03f081d4bee10c8223035d4be612880b705614bbe12a92ee881f16ec2075277893616ec31483f504a202c401f927690fb230443e52f78432088c0da426f8ba6016413752f58ba21ba2979d25b02cd)) (q (ReplayFast.packedGroup 6 0x11420386c599e2483a360c6c50d811d463978750a93b173c92a549b8d9e1b84985549982024ff22c9c7c70b25525e0c981aea7d3232c432857d041a14d2608c5550e5a1e8c11e8c1127d152562259310a927023c4868264a923017c01c808f25961022a47c1d70e8a152aa46c103020a00baa45c1c9038e522604d8095005d32de65b83eea90f06ec39783b0a90b1c0c1bd54838f4615542be54818f625202a0bc241282d5206120857ea8ff1bcc0c5835ca8fb214c42f48d590ba2352a3dc5bf08191d569c08754a8f3215c467546f8cda1a42950c0bd04b24a829e1d3c30af547e68fc946ea8ef35946588557174d35962aa8561174134fe6b294770a4234fc2aa8d42a8ef2f2c2b08d3c9acb148c28f8d610aaa3592a3ac51f15d151ce32487548a3b066c28e4ad78aaa2b5aa38c72d27ad51be5a5946d8a422d428fcc5230a3e2daa8e5c6ef0e2d0566808891b2396126c8fc415582b2055411a546ba3ea40d424791d697cf15742af855317cd51a62708514a8cf519c2ae85611599519e5af855f15ad482e90591d2a8cb1194310546387ce072c11a546196f215545b85437831650daa2fc33b27f150a6a14840aa8bb18d415f53c9a5820b62986c24327914b4e2b186470f4208f49f492d327ad188e11c87a101aa4c32310c6210b2a188a959c2390fe2202c959545b81aa08e4a2cd3e928af488c08f545582e205f401747f58fea047aa29c04701cd4e6e270851883c708e49cd81e2a8a3017c140544f8c7a0b02a26c23d27d1218643081e6a89715842ae8bdaa8930124051544791462322a22c2fb253d510e17d83b0a883053c18c543f8336146aa1ec1930a354f5e3d193d6a8774e042be5439880610042a454378de60d6a453c8c30af9143628688a08fa31f444535435a7460482404c1211012079a430c80b10c11a563248694a5a723243bc92d2a71f15849c7543383264b7aa18c7ff106550be270925ea85b20b4153542b8fce21faa14c607284f1f0443b5425a6560282a11c80703d150860c881b0a83f1744135541d917a2312a0dccb72715506660e81e9101621baa0bc0f9023d5056678840ca61b191c9865413838e07240175411846a0dac17447f58fde1fd2a07c8bd113d1fce2fe80870fe550360bc81b0a817105c256540981c2195ca03c7e711dd50163d293b2a807227425554018dfa1e729ffc46b27fb19c425546c18d821e729fdc67105b14fe602a9226a7ef181c9fac7c110354fce43788cb0afd4fc601f80e0a7df13842a587890a314c3607b866f26194fb607b811ea7d71e4417453e98ac24f9e3d1857ca7cb18d415e48af8ae222ba9f1cc1d0ea24f8646c8868a76708fc06b8a9a916b05d40b6802e87670aac1d9450d916a14329d6c17903654d1e12193469fd34eb43484cf1904621fa675d2230afd339e41d87e899bb1ccc235853499ab04042564c758ac231d2667c23b0ac24d1a660c7450a9d31d611e80d3271a4ecc46482150fde047a608c8c511b21d3a5dac19106ed2c7602780e89537307465b811e93d74eac348480d901a24624f4cfe905964572334ccf118ea30444f589e919ba2ed466783df0486339c9e48cd510d621bc42987f1268e15442a98ceb0ade1ce40e6854d163a09140bc820b019a02fc3348a9b05da048c08f83eb053a0a4c0798cc08cd3091404f8669244206ba9efc21d045606ba9eec19106f14f6e03892b8a7b31e8c2ae864d27af4e442be53d5996e30729e9c7a518394bfe3f8880b25fd04664048118a5ff4bfc08c53d18b9a09aa9e7c1cd0a994f362f78438a7971cb429a53c5859649fc9dfd2890cad4ece11e93c4998709140bc820a8d2b1e84661938c8d1f1a543ba868e99df08f42be4cc1998208d2661c8c51192236446d8cc299c71ebc60e4cc38ea21de43484c7598ea337265bc7f110dd31d66788bb5199e31d41e68cc30f62090c60e886f0fe2339c66a82cf055632dc6778a9b05ee035c08f80f90976338a677c2eb19dd0b3e12187b1183a21a441b82cd059e12749a34cef999e31d46738cd504861ec460e886d11b633bc32586910cda12f46714ce784861ec460e886f119615fc9a3851f0aa6339c675921f8ae2138490f4bb5976a4ecc9df53c98f6230729e3c04b244d4f169c693c3a57e07a29e0c7bb0fee059a9dfcbb5047a333c9a3c7b1268d4ef60d98191073d4eee07c937aa773170c30f53b791b61a4a9dac1bb03d14ece2af8cdca76302fc07753af83d24afc2be53ab90e223fa9bfc7bb10e94cb6025932c99e333c49bf93aaa75b4e942bf53ab99e2333c3d2824325520fc29d4d32b01494e9e2be93a5919623f29d1c89d0fd14e8609b80a8a73f19c416d539d8bca4c923f9c1210fe61a4a9cdc12310131fbc40453998f8e21ea9cbc68505ed4e56025805503654e4e11581b4a7231d449c0c8d911894dee9118120a68f4aa460e5339a5520fba99bc835101d4cb62e39226a44b090406b92250af94cae036806f04694ca63e48802a63b170430d52b3a56607a2987c21711a54c3608f86910fe71fcc47f52ff842a07a297ec01d01414bc6122937aa5bf10a428d52dd81f2048296ac04b24554b4e46d8690a59b056c363831ea593095c99b5239809e48e2955c251265945ae1fa916aa537095c9c0529388924c72924c2572651079611e81e4a43b0fd496649258802) (q (ReplayFast.packedGroup 6 0x167c02283e707d6007403882c31b0a39941509511058e483a679c3e907d60a2240bc3e707d252a4747430b87ce0fa475186bd06720c6a147d4e507ce0fa41f58253051e3b5c7748e351e2e0fd4a538da5088653546ea849b11e221d443f882324fe33cc1438289003a167c2ea82c3102618a474143098162037a147c30906160a3ca538d8c851f0a3ca538da8851f205c6ca9505051e18a46e2428f902e365414786b51b213656a538d949b230114a7283e907d60a1c14494a71be600742cf8d911b322204243844110ea14dc20584971b410a3e40b83f5051e094c40a88831be753941f483eb050e0a24a53805d003a167c6c88d95090a110425188cc902f01141fa828f04a611a424686271be638446798803101e205c43e88230f9649b4205428fa9ca0fa41f585d50bae0a3c0388d909be71e3c1f3879907d20fac6f9859f0c820a3c00e82ba9c23123402294e504ce208443e840b0882529c6c84cf387ce0fa418182ff19e537ce1f383eb058e0af46e2d4a71b010c2e18494a71af10c2612994e507ce0fa41f58dc505420a1c1448e1d1c4238e402e801d0b3e17541fa8039089e0b0c70886290612389424284a3119a22044418875102a23c435a951b1c510c2631483f504a60f9c1f4848d016e102c43a88130f760c2c1848cf29b8b53941f3950f1d8e38847768045089e39c476f848d081621fc41188c1241e0c8c19482cb1be6534c6e24e71889e0114a7295051ce20b1ca8cd415241d543ea878e1d1c725474a8c8e24aa3b00e42248061091a5472a8cc0390bae112403083f704a6541470886292a32200c35a8e292a365476a8a840aaa37125c2778e30aa3300e4224887d0819544601c9510aa1f112403080372a323b6ca8783e71182483c19183291bde0f4416582031b81546601b844900c20fdca8bc9112a2b21fca89c7dd011d544622480612a1f2084a86c7db011d54161f383eb2a0718fc06482c2855b2df415683eb07d2165414454ffa7ea1812a7cc62910253ade72a8b569d63004c20a4e698c5a11da72ac52116b92cd62cf8484855b2df4a72822d07ce1e1c1f4879507d653e420a843d294e117c28d9505050e0a24a7f805d003a007c2cf85a10baa1ca41618321120e39a47448eb11b123aec2798eb72a061ad41fb84251116221c3e382ad1bd613d472a8eb6855b09441f383eb006a05040088b35055a2c22a85cddf1e1d54263e38886a7ef16e49fb88c0aa0f154c5b85505845a087c27f81aeaa073ac42828eb6aa031ec42a9891ca9ff0fa4a7d54fd94d20e1c53554fb874a1b7c1ce525b82820ca492d54f987d20fac0098286a9ef1ad440954e98f922082a72c3e907d617bc03e828ea9b30fa41f59316a9730104195925a9cc3167c00e828e9cbb18cc9574e59803a03a2724c3eb05d9377e1f586a302620bca5becb7d1bbd391635384c29c8302cc41087e501c138f6257924a9c1b01cc21c4db5816e18b423c4d7d816603825bed4d91c1a01047208b7d0646391472c92f31b6a5364706804116fa0c8c13385b30b7e16e47248e5d29ca35f26dad4d91c1a0f9ca5c8e3d058e0b147308db50ee208241eb4e459c825364706804116fa0c8ca7492f31afb35f4a6c8e0d00823914a6c8e0d0b7a39842dc8e5d29eb1db435086649c8b53647068b7d0646099414e83451c8953a6a6c8e0d00822df419183eb29e639242df94e91042099ca5c8e3d058a0bb40958db4a9d3536470685bf1c8201045be83230ffe21f40b49279092e39843b694e8a9e7173ca78c04d08c21052a77c7ff02cd53b610483e70ede0f5aa75c137014552e6a6c8e0d29864f94a5c54e983b639461f383d69c83050c0a08e511c82539e1f383e902b7056c3638320a9cb118ca71c04d0829377e6ef835116f9538635082eea9630faca5854df80a253762e8826ca9b704ac17654c387ce0faca6154d9869e2df2a6bc597002a09b2a6ac3eb02620bb29f2c3e707d64f92a69c20307a153462e692eea99f501c07054cd81620382a65c055245553263f0881ca98f113420654c587ce0f4aa61c0bd0575496e0b3925b1181530638483a0a97f11242eb8061084952f602094bb82ce496c13254ad8882175c98854ab8d6a39560a384dc996b2c642aa8b1e96fb2df4a568e4096fb507c7068b7d07d20fac65a8329064a39546ef8e45073a0e7c0d48d7d2956306417684c105dd32d61f483eb16fa32d41f38cbd283e383463382ab1c7a0af415d8635017a52e673082cb1b6952de0ed83d4a45f01349174b7d96fa0faca59c13705d952be3b683d296fb0fa45be839d045a0f9c10f81af02f20f425bece45295e38345be829f053a39746be83eb026e52c635382f496fb3914a5b94b1296a52cca5881790dae13f45be8c130ac23962a5bd4b11c8a52d4116821f036152bea58822d043e4e1c2e89227009652bca5b8e44a95f08b410f83e9295d52de0d694b595ba0e1458754b3a9620fa4334839f1c8a0e1c1c48c089cab52b472083e9064a0ca47228ddf073a0e7c0d487251caa35f42288e5ca96352b472083e707d252c47068325065239146ef839d073e05e436b83d4a96352b4720822d043e0fa49c385d11bbe489c193804b1c8a52be0d7839ca95b0f9c1f494a8a9570a843928e5ca9531af418d54a787d20faca52c071050d528e1f0872f11a1528611f8a9aa93f) (ReplayFast.packedGroup 6 0x16ec6d453cd80fa4f3256bcad715a154f63db8728a5171ed4945553b880e54e6a138604aa6f112c2db95358e220a64303553380d209faa98c5e51cc954be16e92b8aa3b02cc249951caa5b0b147b2552b8bc610daa94c3b52629549645487f6aa471374a8dc009084953be39c8546a9db18d433354db87960b02a57c6350cc5517616e945ca8a31a8c33154198c6612129bec2bf25e7167c95c52db8c7e121a918c0b3092a037a753c3b5063d381605986271c093a8e2eb844900c2108a73fc62905924752732c35f051938a62ec94509c2b175c22486069c13542426d4e05892a11da700c35f063937de40081669bd74bcc93f4de78936102a28ec7050a39378e2cb8595095e10dc00e84849bbf01141334dbd807a00dc7914da5851e0fa414a8293073a0e7c0d487251b4936b6918881a9b1b0d441f382071bbd2eae3d8857c83c736340f181691d4616fc02283e71b5a530c5d583231c2a52bc6f14bab8b7e01145d5882110fa49e46de94ed1c024b6c2458e051bed36f60228bab10421ffc1f3816b03b636e6a9183d0975716fc0228baa9b5b0a3c6dc8dad1b7a050419482912975378e6f18e0906523a9a6f1c5bf008a38a493c887f104639946f38de3058e37aa732c32926fa3992714d2db1cfe0ca4714537d858e38a296dce01092e3822751c34507ce0fa41e986d7073d39fe16384971cfd36360f181691d1e37046c68dee9d130f9c1a294ae9b1b0a3c1f58e890526536c6c64e8980820ca40a08e8929753a7e1a28eac9d1316f474194f51db5209e744881904ca16142c0830f104e09f2744c8251082549271cc23b283138c609880ec9c0b1db46d844df828e137a6f5c5bf008a0a3c1f48267241e0c8c19282951bd60e7c3928e049c5316fc022828f07d23a7c24b927910fe208c133920f06560a54744839f0e4a3a8a70ac3e70412377e3b783d489bf1ad426f4db18b923606319866697570a3c1f5826504ce0a546c082ec921321c448448478622211c4074a978f560fba0f1c1691c2a38740f18e191b620f9c1a28a9729a6376a54bc345008605041f383d307a22a5c0ed8b2190fe20040b14a978ede1db47188e39092e103a534c1db07a1078e70a828f06ae36c40f185850b7638e45348a96958f4b6c1874a69864e29a46ed4a9787ce1db41e983d706a2076c6ed814100864df20f1ce151bbe36c46ed81e314d30f9c19194d283c7376c0f1814709ee38a20f1cddb051e0d5c6d8813109ee53bc71480390d6a0c3c42288b109be0f9c1f48a69161a32f454b81790386078c5d54a6987ce0fa40bf8183164229a456381c303c553be147835709ee38a435a830f108a21f493c840d087a13f47188e2d092e112c2668e390d3e38d26efce151b620504021832729de38a40b387fd10f649e46ef951b1c71549613e8589061d548e37283d6a9df0c9c0218141051e0d5c35a830f29de21120b4c3e707d205a4a8b8db10d7a0c8400b8025251d545e1f383e90d7a0cf418d4e49904a09fa0b4c2f902d216fc19c881682d305a472454e7802e009407554b18c52194a765c01d01d5372e00b802501d136a693c888d0ca536662068d75a73213720b4cd7502d204c46d641699b5205a46e5828f008a045c148832b04ca20843ed94eb0ffe0cac022812b29ce0f9c1f495291b31372e147804505220cac13288210ffe539c6e54da9826236f41f383e90d7a0cd418d4d81a9860a3c14983eb02560bbc6d28d810d420b1c6d441699aea05a476b8dc11bde52c408b82f91d9601041478817066a3ab4148826510421f6ca75812b1b1953ae02f8088a953076c0734d7587ce0fa419b94408587169c333416987d220ac16181691b5a01141fa828f052a52a46ba805f089e545aa54c045051e176414a94a9081a21dc3e095230c0952a62258dfc82d30b0ca548045051e0a5446088210ffe539c0b48dcba9b2372aa5ac017003e53aa0b4c045051e0a5446088210ffe52d409d816903b65492a94c14302d2076c35e83212a4b005c012813101d152a61f383e9064652a2161c2f905863b2e19188168587539c76783fb1b820a3c2ec8295049e0f9c1f483eb2a4a0c64a20831b027600946f786ab0b4e010416188c11cda2064454881309be18a431685271db639747655525851e0a54a9288c10082549e19b8deeaa4b20843ff94e71d9e0cfc6f7804129b1548e34283eb02560bcaa90cddf1db5547e165920eaa3b14a423c5289a512194aa8ac0e10ab64932a88cdc1058a39b2a87c5d3254554162eb8604a9b3050c0b34b7d84ca33c4205428f96fa536414754e5840603baa5ac3e707d21af419052b7a5961032936c0b1016639b4a828eca9dbf00e420692cb01190a3e5be8edf051d3c5e4408eed90ea1032774c2a300725452417c82f08153b7e1f483eb050e004c1f483eb26ae0a22763c59f0ccd3a4e009826c9cc30f9c1f483eb055b0af473082ba851f0ab41478e839d0616e42db8e1c9d073b5c2df8e34851f0ab45be828f07d61a8c1774e718b2a167c3314e258d0a1812710c633256d384635184c89be752d46034dd58282059a6e2c061011d3686020829d292536562d386e89b231db4a624d85a7ea180a679c04506175054132428f87ce0fa41f5828f061633cc6c2801f064216841444d8587d20fac1434cf3a9ca0fa41f58e8f1d263854753828719e6)))) (q (q (ReplayFast.packedGroup 6 0x137c24485291df14fe674293c9876a0f42362c0450d8a49e26b1cd6326a34e1c71b4d638406375c0f2876d1e320b2c36b8d6316094c1e35e831e9d87126493c4d638a423c326afc5730ae24d9472f8185260e004c02780491c6e10d46eb8da7087a12646abc29329212cbe5978ad097cb0d144754b2f8aa62b32595c55316bd2b562ae8b5891d73c4c2b788eb11e62b543728ad795ae155c2b08b7295ab23ac4798ec31e2608bc3c9856f079e0ce41bb8ad516562cfc1c386df16e12b562b78555168a2cbc1c386df28c123ce789856f1632154c58948eb9d863c4c2b7832311d623cc56a8e3706560c947038ea504061af40a78dd7063e0ed474282c5160215545834ad59e2623ac47983231d8617445f28323299523ce19181e50ade2b5c4798e370ba24bbc6eb81e127f2381a479cec3045e15c43c9857311e523ae7618f1303ca08bc2b887930ae623ac56a8e3711e70cac1928e071d4a20ac78684f711e60de256acec3064617449778dd72996381c0f086d715aa0e3c5614bb3a9a238da479d3651e06141477548eb879a0c8c761822f0f261b5c37086cf24362f941bb8173063d07962b8856f11e63b0c0f28b6711d63c4c2aa8b6d0dae1b945d98b6a97cb08841148e0704164bbc5f24bb3962e0e3459e48eb89f23b642b9857103ca2d842b78b6716ae11ac6ac8ef883cb23cc1178221281a23cc5d98d5f1db215442b7856d0e921dc44758ef90ae215bc2b98f190c4e16ec2468d4b1a8a355c6eb81e50c9e23b4098887d098a10f420341e5845e15cc34287ad098613240f293509aaf12342dd862707ea00fc489887f10f21f9c3e58d570c9d23ae2b78573258a120492584832a96375c312859f1d0a007478c92d705923bac1fb85bb1ab223ac4894d5f845e088427d81b09aaf02cc3368d56989b04049fd4be5865638da5d9c22f044223cc5d981b097c715cc2624bc3809609c25d9cf131d8615c42b7817902fe2f0c5d986d717c6155c6b0838f18992f8e5f1838f170d2ece2b8856f19ca155c5d94bc3978615c42b78be49aaf559c3d680dd197308f4ab2857c97cb358c2ab8be4978715c42b785550ac22f82479c8f317862f7c1be86a30ae215cc6a28f1902620bac6508dd71a2e32e416487b124123536080867127912f7e5ef8ef90d463c6424a81311bad2f7e2b785730902120c6ac8597002a3b642608414978755842b984c511e608bc2b88221178635145ef8d5f035d2f7e2b885731a8a15bc6ab855317bd2f0eab088f30ae215bc5e18d4b1a9a50b40bc8bd50aae2f7aa16c22f044206ba6a6c56f0ae255844798bc31a96353407c82410ae6131421e8221045202040d4846108b63c347038c3f1db23bac439887510f6220445b92910a4a1ea4a1687ed118e046c2be80cd0aa2155c1058bd4a85b0df4a164bc38ae613145e18d5f88c23b646ac8ef9091a1a8c78c4bc3845e08840d78d5f1e26154c5e14d5f89f63b646ac8ef9091e375c102c20501d935662b78573258a552c6eb849b1e3135362b984c5045e15c4110856f15662aec55e855308d63c4c77c92c52a96375c78c849b1db21184ab448f38ae61324ab0857311e6130c04f856f0ae2352c1178221035e2f0c5efc4fd1e252f0e2b8856f0abe05e45f048f3aac208bc11085730986027c0d795611a9a1eb42b8856f0ae623cc9628ef9178611ac0f2855702f22f520f2c5730ade4b1477c8bc308d603340af85711e2608140f28bd4978703340af85710ae635142a98f13040a2f7c0f2c1bd03c923ceab085730986027c6d3843d1a9a1eb408b837d0ae2375c4798d450aa6247469048f38f5a19b434988fd11fe232c43888f30afa15445e148f38f5a19b434988fd114a00cc108823d11e612ac030846b0166022c06e87e10fad35361178571044215bc2b98d591a9a357c23585531df23c4c26184c9258a552c04f8dd71e32126c76c956989f606ba9dbd3b707dd559e3d6938d2acb4e9434955638e662354a224d2380be48725e1c571045215bc9c58d230aae330c5e155618ae22bfc2b9857116c215bc5b38b572ac655842358dd71e323be4164924b1d094ede9db886caac315cc2b88b610ade2d9caa59560aac715cc2b88b610ade2d9c962956196ae11ac77c555184861ec4396855511f6551e9f0874eaa87148c21e85710ae63c346cf9541889e11247698ee5086a10cc9e8c0130b2a1052161cdd71ba24f44aa087090e2236fc1a585c90eda0b0c9765541a7a255446eb95470b6e550c472887d080e552caa084fd1ba555466eb9551270e36fc6d98295054236dc6b9955f80e201240d4955d826e02829e8cdaf1bae4f4436f80432a8e16dc206887f100255643b6955b87b6076c0b153d19b5e010caa385b7081a21dc3e093d12a8655446df83450cd24bb4aaa86bd1b660ca46dd53d19b5e010caa385b71ba2103443f88010e2236fc1a28daf2ab2059c97686bd1b760ca49e855598ae215bc09d8143028237346dd86c709d54f469e88db2aaaf100c96755558b9a554e1a0826aaaa30a7c1518db31ae64c7e025931eaa9f371c9b28db6aa9b17349fc43538b9a0d4aaa5c56f0ae655263198480aa8f15c42b9843d089e11046b98dc72a8b01cc21a55438b6e15c42b994ad1b8e4d946db85d90c0e10f4227843500e635caaa0c48b093237229f1c7a50e5a4f8aa9fc6271b53) (q (ReplayFast.packedGroup 6 0x4bb49b28e130e1238fc14a9310a64f13dc27f87850ae21e4c2b78ed91e1a4c9c7698ed11d9a3b54294891b0c4e352ca8e852111222d646a887c70e520e6426f882b1d214c9e0f293271e124976225925d270e38ca92ecef71e0202cc24d83f5122621d4920862708f214b470288790f9621fc3f3803f0b6a0b2ca4f923101c20a8411c925ca64f0fd448988790f9621fc3f388752482126c01f81e50b6a15c42b98f191de23bd42259327270e389ca4f82951c9e4d9465085051dc14c9e16593871c4d3c6605986272a3a11e478982cb270e38aa789c0b32a293c360f287850ae21e4c2b78efb1e2a3c447828edd091e14a42db803f1a9649e4290887516b2354445487290732137c4158ea89e07112c7844ef99c9e3ad474b8eeb86be20aa76cc6351d8f1724a284ea78b7e377a752c017264d3a161a881849cbf15bc2b992c49c6f220445484dd09b61624235841e9c0f080c0c24dd7825a028265ac0690bba108a475c131098922b63e387c4911f4d2438c441b859253320f2c8eb1e0607947898cb51df214a4aad8ed90836000c26f8ea51bae381c19f8e851cbe38da001c48d0c4e22b43e3888f10f611e4001840e9d0b375c9c38e069cbf375c703955b1db2079478988eb1e0632d477c8529083612343138045081e21d492088a908f2137c05b8ea51d0a1af40a78ea69baf556c76c81e51e2623ac7818cb51df214a420d848d0c4e010c0a1840f10ea21fc92088a9100211e426f816302ce02dc75281db06464fe2475c1e51e26106c65a8ef92ab63b6424685710ade100c9678ea509ee381c0218141081e21fc400816302ce078419183291bae09a471b41e591d608bc11084fd09de3c0c78681af03ca15c42b985051dd6355e22d9544976701cc96b48f38ae215ccaa1441b91d6079411782211e32106c6eb85c911e63b6492a84f309fe3c0c78681af0a0a5532479cbb311e63c325d9cf0d080a106c6eb8f19196a3be447581e5045e15c4110856f1aae381c0d780431cbe100c96784ef1d4a3c4c0a0848b10e621fc400816706460ca45d94e5f8b923c0c28085050ed63bac0398ec725ad355e20d8dd71e3232d477c88eb03ca08bc2b887930ae613f40bf84f71e265344781848b1c6e14a428280451dd610249b288751cbe22a426f8ea510560de40d48d56aacb1dc42b648f391e610fc7754d598b2a3b1a20dcf192ab63b6401f8cb51df23564789849301660fe40f285710ade55947818403259e13dc7528e071e1a094c0a081e102c61fdc3fe87bb10f61024479841b1dd555964758d592ab63b6401f8cb51df23c4c24981e5045e15c43c985730a5255940bf8f0d0a0a3bac9b288f3081221d445484df1d4a20ac35e837907324bb2ab2c4cf0a01556e47581e5045e15c4110857309e613fc7818f0d035e1414775954380e6115c21a4d599ab2559419184fd1c0e00ecaa1876b03ca13bc7818f0d0286141477588f3081221fc400955aaacb13f4703803b2a8607942778f031e1a050c28281671dd61ff4479887b081155862479278aa9b115c7755543996a3be4475822f0442123c76c85cb29e206ba9a8c14302c548a602c922699e349e46788dde996b32d47818d638ae215bc2b98483090200942d384ea996b15bc2b98cb5258a375a65accb51c0e4e1c71b8cb51c0e552c78c8d63093a126c78984fb1db1358e4758cb51c0e05e4aa58f19059616f472e8e850c52358c3ef87e70fca48ec47788211cfe195c93f83a91b4d39762b78573019218fc2444d63807a552c78c82cb03ca15cc18481171cba3b6426284531ac539761fd8629059616f4489927710fe21e41d488230f9649fc32b8da786461d241ea4cb582be23ac0f2822f04423c340d785051dd6116ca0648f38ae215cc21e844d086a01cc6d348eb91e61d2447581e50ade15b40ed8cb51e1a147c27c84fd09de3b647038f03008621cc0a18b20996b15bc47588f30e9215b465a954b1df213e476c848f0412375a65ac8eb1e3232d46acc4f91db12f7e02c85d3245123ce47581e50ae623cc78c8d59196a3b642768f0d1e061414775845309862f7c2624d5991d61dbc5af4cb59ab2123477c4b65895a2cae3ba857c95af03ec07f87ba91e715bc2b9954b1df223cc5b98b6508d62d7a479c76b11d715bc78988f311d62cac5b948eb9e2623ac65a4ad591b21d32475cf130ade23cc56b88eb068a2f94a168ad51e3239741018e0704d238dc16383291d0a0ed47524e5d844208a46eb820b05964d4256acf130ade23cc56b88eb068a1724aa18e3715aa375c16294ed1d092b56789856f11e62b5c47583452a8638dc5f282031cba381c77c83291d4a5184781852915a9550e11082292a9a5344105542d868a0f4a6afc3b507a532d62aa856f16012f962b78cb491e723cc71b8d5f1c0e2f94789822104521db42e88f1925de375c10581e1093a2b32479cd5f1c0e2f940f288f306523a94a308f03285a358e6b18eeaa85b15cc2b88f131abe381c5f288f306523a94a308f030ade1b5ca168435281a01cc77c852916e2550c5a654618ae215bcaab542d9abe114c280540d8ae215bc2b98433086a167c00e84889aaf355c6d34d638a0a3c326afcbe51e2607942b785731ac64e1c71b876d09ee13fc78c8f0d1e063b642de8505092e011493c8eeb10ea357c4548025003e053c96b8ea50b3e) (ReplayFast.packedGroup 6 0x141475955659b1e3abcaaf8e4a84ff176402f829b04fd4a1e2dc9286aaab16e4907535d80925572774c5710ae6018402f8eb19dde4d947314263889e3ba206ec26309fa03726a2c34d24552f7e1a183da8c6b18d41604803826e13123b5c5d90bae1c2e70793651c451bb6247844b081518ae12187b107de4a9c9ae452da856102a06ec2631bf203746ff84f91be200fc0f285b7091e110420588751102105cab38d670ae215bc2b9862b0e161c342778dfb0a0a352c2128d451a5e14bc296806300ce12945ab846711a6027c10b8241156518ae6f8803f03ca16dc20588770f82559c2b986010d0a130c264813708cd11ce2228dfe81bb37e413181e51bea559406e8df108e6382c2e584530ae215cc758843488e715cc2b893651bc223cc6bb805f053600cc2768dfb049e02cc1fc95670b6a189c23988192a3e2f7c6ee44738f76135c40940dd83ca37e4247803f0b6e098cab2927901ba1d24239876b1c1511ce43c87cb10ea490443e8df52ad2123c2db85730ae24d946f0824f07f2559c3138e050c9e200c39886ec81bb37e4247803f03ca16dc93c88770f8221d4920887d1bea55a413195650ae615c49b28de1049e02cc1fc95671ace037440184770e62555470584730c0e18143d3866d0c5555561318df92aca15cc2b88df526ca378412781e52ace123c01f85b724f221f41fc88030e625554ab4c5710ae610f4227843500e635daaaac5730ae237d49b28de1049e559c247803f0b6e49e443e83f910061aac43a9241016611dc43b87c10dda54fc300860505961c2414c8ddd1bda4a061a292f48ddb15cc2b88df526ca3784ab38d670d0e1a243158299052a0a6c6f68ddd1aee0d04940826a8c5721dc3e08875104a181c37688d3114a12b407f810104fd11ce14c82952aa90376247803f03ca16dc93c887f0fce5594059856f0c4e18ac239856d0aa215cc0ed80dd2ad23522ab2c0b30aa207942b7956503b613e46f885b7007e123c2b592791aa621d443f92410fce11e406e86270c5655a612093d6aacb559427c8df0aacb07946ff80b30ade16dc01f848f0896102c43a924108f2189cab28e0aaacf15c42b985d90bae37849b28df4aaab37b4aaa8ddcaab711442228d7711e637d2aa6c5710ae617642eb8e4f26ca3b823e8c7d10955548e2c785872a45550e269841d0f7533ae07c824119d60482a8ec5710ae617642eb95159c964d9476454dd80c211042db8573098a045c76f54d18ae215cc72b93651dc952de1508dc4a7f301240d4932780e2029a92ec14f063d3c6608b868509913c4e2b885730bb2175c77cce5b26ca3b9a6b2c05d0ae215cc9b284351cb6116c02f8da299631db4a7648938c6a198226cd3a50d21098e06681e5044208a41318e031bf2082c26c8e0b1df23c4c65884f31be216dc01f8ec3112621d2658ce03019a0884114820b1bf614a42b78d650eda32c2789c49306463c4c454834f1bba16e401e8f0d104221f493c8df109e60ce46fd8e971bd13c4e19188191e1a0d3c6ee4f0d8b7200f41334ef984c6380c6fc80cd044208a410584d91c16079477c88191e1a0c8c1a783451bba37b401e829f11813c3670180cd044208a410584d91c161db41ed4ef98b9203341108229041637e4701876d11260d3c6ee82c529da379274bc52909bd224e3b688a92482124c1ec88931bf614a4a8e84df0c5a37a473bc3b51bc9224e3b685c90f1a15c4114856f08064b3c27986bb078e37c46ff92ed04b218d42db803f24f2112c38485b10cc221dc2ea868511231f0430044d98166124c0f285710ade16d431384d91bf613cc35d8df109d600fc93c801710ea21fc43c92410fce1f2c23c8f13059653746ee44d98c4e0fe40f285292a3a22544489241106a1f1c43a88e909be244c6f48df10b9e224c6f284d905964ba46ee44d98b6a49343a483b509b1224e0f285b5059239fc92683a90e92136619c83d484c7079427f84f7264e13641318f0d059218a473b8e790752475493b88331da23b3476a88932a3939de31485b50162094427b84ff1cee127477c8ef11d9a3a5c35a803f24f221d443f88a9296d3be677c8ed10a52547444887c709be3a4277cc49d007e49e443a887f10f249043f387cb1e3139de784925d1da9098e0f284ff09ee4c9c26c80b104a2098c7848f011dee3b541fd862d0b6e00fc247927910ea21fc91d88a91cee39e475081470d6a137400888130a0a01742ea92d71dcd39de1d491d506a60b14719426383ca13fc27b932709b202c412887850f2639dc7788ef51d9a16dc01f849924f221d443f88a910464fe42c794b71d2e1af419f835325da389c394826306fa0a5477c54b789ee3bc41fd8ef50ae215cc0a384dd0022141402e8ee1086a4d94727805f08b6365a9fcc8a924760fec058825127f239e474b81470d6a137400888130a0a01742ea92d71dc14fe61d491d506a60b147134e778c5a39dc76885292a3a225444888350f8e137c7488e79075247541a982c51c3d39de3168493016216dc01f927910ea21fc91d92410fce547473b93871c560b14070876d06a252da73cc6bd029e0cfc18f4e77875247541a982c51c5513662b885731cde39dc73c8e7d1d0216dc01f848f0a52112cab0887510fe21dc43c924111521f9c3e087cb2a3a137c78c85870b1e399c74384d90d7a0cfc2828e7306a6))) (q (ReplayFast.packedGroup 6 0x2f925b5c5d90bae4c442f98b6b08e61dac14f827d29a2160418584ff2a390c2e022844b06152dae2ec85d72622534438887930be61e14394822f0ae208842b7857302be06c44b18b6b0286050477192cf28573a549b28e4296d708bc110815f0362175c2ec94d126221e4c2f987850e521c442b88b6b0a3e15bc5b88581267a547472a855309f23c4a771c5710ae6394c9b28ee2a81b15c42b9843325ae10f402e808ea7fb15c42b98d9326ca35fa9a1c04f25ae0074a7253118ae215cc75993651c8d4bb605e94e4a3ab15c42b9954ea2d70a541508d7e8ed715c42b9876a9e331e143c9872925d93c3635882c29ddb38dc758c8812a3539de2b885732a89381e027822f0f26053c41583790352381a6fcc7dd1115379602f94929bbf15c46d7c521162d359e2b8856f0e2214146b042c38586370a46ac4ff04f90d3613e80dd0d620d32359c1a902564d0a13ec0dd1b5e09f470586b18ae61a8c74344778b96495213ec4731bba03746d781e50d6209f437384771be2014c27c8e5f1c0637e424884f311aa37ea23bc6b10b7215bc2b9804508ee208443e840b091a4b146fc4477864616e4132829f068a37b213ec6b303ca11cc6ee85b9049a559c06e8daf08ee16542cb85cf1be20fd40228d071bf21234205887510fe48ec41288131046359c6f283e51bc20a5413280bd05820afc16983b51bd20bfc13e4d678b72093416388df241e4a1c16982951aee4f6c6f04d078ade15cc05f84888d67189c3148df91cba3792358d55f1be2556c6ff447783ca11cc6ee80dd1b5e15c42b784771bf6100c96786bb09de13cc2758de91be2005c0128dff02621ac42dc8e03092e101c43a923b049a559c1fa881310fe208c6ef8de50d661abc43b87c1008a359c2b880e71cee0994302931106060c9434386890e12234437488670a420f349048d069cef0a546f082dd05d9377e16392f90606377a23bc4731bba03746d781e508ee37c402984f91c06397c6fc849111ab14a42b8856f082a352c6ff850508a637d223bc4770d63397c6fc4477808a0fec2dc824d2ace359c246840b10ea21fc43c923b2482204c41187cb0d561ac435686b51bd239dc7588de5016e0b1c97c88df08ee11e432981c3076219c434488d49d6302f49474e77802e011c18f8d77250e0b1c73b4e8782621322709c57311d5360e22284411da532b612885b529f111ce9c3847299570d04915447381ba537c6d7434d858613fc6e140dd81ba552c6558dff01ba32ac0f2834d08e639746f28629059202c42da84f91be200fc24d955f11d911ce2398cab1bba17442b8856f195a37ec35d84eb002e09b2656c34d1956380c24e80cd044208a410584731bba1744267850100b215c42b7841508a637d42828d4b0aae2f52655c34d08e6037472e81e5270e384c6558e33195a13fc70f4cad9c5e00fc24e8629059202c42da844b22d6102c93b887510fe0ea445487e71cf2038470b855b09be13dc7154cab9cba384c31482c9016216d427d8e1f007e126c717844b11db45ac3a4942a8efb17642eb94d089a3112ca4a942708150d360f28e0b069a16dc27f8edc869b079406e8e0b08e638ec27b8f051cba3a1c26888a30ade15cc24086250b2e0d3476e803f1dda0fec12888130d6a517c754434d869a09ba239c0dd03ca55c46c184731c16228c3be8d631e09228e2b885730bb2175c758477d91463974ab985b9049a15bc2b9877d0c4a1202451c0b11cba55cc01e85b90ade15cc3ef8819241e3c34943829f052a0c8c6d58ec51cc601240d49343022e036c0ed8483004a06123bec3fb2476204c8ea86b5075239e475444d1887a503477784451e2111ce6c180dd1cba55c4ab981e511da5594268843d281a11cc6fa44d18ae615c42348d672ace37ec2688de126ca37d431480b1007a16e4126877d054235dc09b8f19098a126c2308df08efb0fec31485b9049a483c40c881b2476220440987c1055e1ac435686050d0e1a243be883d11460b6ca4c8063084513461fd8629016200f42dc824d0ae215bc2b98295241e206440d923b10261f0415786b10d5a181416a82d70d121df445193fd195a134465555659ac60372aafd569088237d278cc3fb0ae215bc2b98ca3193e3284269841d09a24ca2476cd830c52037472e95712ae600f40f285b90ade15cc6b184830902005400e80250b3e4b5caaf8f192a3e49fc943829f052a0c8c47684ff2aca194c34285fd0992102c08b887f0fce0c2278cc6290ae6208440e87e50f960c2478c8652aabf126c27f803d0b720934764951d1da20fdcaaf88192a3e4a1c14f82952ac9557e314923b102639fc35a83a91cf23a42476c0b111d223b491d87e5055e533416981db257206146bf81a91c8d360e06e8e5d2ae2379472e8e8703ca55ccaaf9575007a16e4abb8e811b06208443e8ec309fe39baabbc1e50b7239742b78573090215b431284fb0e9239bc73e844b22d555d624e849b1d0213ec7374d83807a16e4a8f829f1b0639aaaafc03d0b7239742b7857303b6081caba8e811cd6127414f955f241d55d60ed803d1cba15bc2b982071d0212746c1955f90421f9407080ad0905360e01e85b92a3e4a1c14a8d832abe38faab9c2cb058a3a1aab8d54b01b955bea13840ca85715bc2b681db24f250ac0704891912221da404c239101155b609b84c8aad7) (q (ReplayFast.packedGroup 6 0x2ac22284170be62dac72584670b6e010c2068e5f10fe36dc3f3849903c253341628f191c1d2dae0af8e5b045e0884114856f1cbe36dc10581e108c22cbe0d78b2e91ab13e4055844502be15c411082291cb623542798db70416394c0f085051795235672f8e4f0ae215bc27c8e5b08c213cc72985050a5234e245cc32906560c8c055856f0ae6235422294f31c963abc748807106be3994a3086bd063a0c6c143859f1da200941d483b505a612247378ecd016e18b4159839f10661c2445c91e291ab0ca41958323008215bc2b98ebd1cae3a7403894610d7a0d7c73282871dfe0c7418d859f05a6050c01283a9076a122473e8ef50c5a02dc3b582b310661ffc5b5816289a3222441040ab89a216dc6d085b301564ba42c644d18156163499f8da109a24ff422785f30156163423988d5267a0c8c055941f0b191c2e0b1946d0dae30445a9458d8ae215cc38540ab8be6163413e80ab09ee3b8a055c3fb0b1a17cc13e80ab09fe3682055c58d0be603748ea827d09a24ff401b85710ae624441a6887f10464a1c72693651dde0b1c1018e73026202aa726c5f30b1a09f406e91d5009e398c16392ed1c7d36862b885732a2916362c694d091ab050c0a088d51dc61b1ca15476b86be0e7a2c6c4d127fa11443b5858d26211dae15085b9065652e40048da08b1b13449fe82a102be088411781af06fa16320eec23903c207743fa458d8ae215bc5758ae915c2148457786d72aa22bc2268c56f0ae613442cf85a10efa3934038858d1c4609342dc8be3087a118476480450ed62354206887510fe48ec400882324520a7c98883452686099c194942b06be0c6c143831d076a0b4c0128e730912237c770534384be059a914c77d0b1a388c5f184611d92011421e85b9081a21dc3e0813706164e5c302476b8efa3934a68858d1c4613442cf87850f2615bc2f980dd04fa1dac8ea84f709fa1acc6838ee31dce4c443948ee10a521c446294be3826e2f8a78cc34f25a923562b8856f0276050c2758ee291471db4330477d88b639da3b5c5f301ba475413e8e4d053e1daa2c6c4d10b2a162e025826c89a32ecc2c5942b09a22f0c71144d18b1650ac9a193111766393418585f30b720a7c2c683230efa09f435e84ff09fa3c647648ee71dde011424b94d10e2213422c6cbb30be6228c764858d11a9228e2c5942b26864c4414f85b928c23b8c1fd8bb3008a0994410881b10fa1f0445191d52ac2244c770954b1ddd228e2c5942b26864c4414f85b9061615cc09684c9098a1a1421e86048b1b162ca1594611dc64d0c9888041053e16e413288210ffe53622c5cbb31c9a01c4117879305f2162c1bb828c8b172ecc726932527b6162c711834986924b522c5c58b0b720ca42c682d31c9a01c416e8e7311464754789c04702560292451c041114516362c6858a91470b140588267103248ec42082af0b1e546a2c6c43d065216e40a08461267a3b222c5ce4d0be6037413e86b323a90c2e2f985d50bb2175c2c593fd1766393491480dd04fa4754185942b0b1a1dae3599310861717cc2ea85d90bae162c9fe8bb3245211cc3b5827d06160c8c2c0934326220a7c27f84fd0d7a39e4a68951d1e263c641da844b114639cc24b82c7293d4d0e5d9945ea45317642eb858b27fa0c2c19185d51c9a1df496a876a8efb0ca4195942b24524c422c5c30b0646175c2ec85d50f1a08bc11082290be602043be84510b160a8415185f50ed64c44239826f02be06bc9a192d72abe393423392b916a20b7436b83c707a54d0e009922a8b170c2c19185d70bb217542c5942b281a393496b801326860ca4915876aa68717542ec85d7281a39342f980dd04fa4d0c8ea540d8bb2175c2c5942b0efa114418583230b0215c42b985f326ca50343b5832901ba09f41a691d51146080c27e8f1309fe547401b840d092e21fca4f87dd058e024c7398117015550362b9857126ca0204117822108e6057c13781af08ce2b8a2c6c30b0be60c9419394f88b171df4228808106160c8c2eb85d90baa08bc3c2857104421e4c2b785730be6162c98881b50e521c445a886bd0b1a4d942338b5d09f2541c789458d845e1e4c726837925ae007c18e458b8d7a17642eb94611dc655940a1803506160c8c2c5858d0baa15c42b9956926ca4b5ca06954d00ba007c3e991d50f760c7c05883b51c7d55a6726956786be0c7400f8e64aa9b17642eb94611dc6050c01a830b0646162c2c685d50ae215cc9b292d7281a017400f87d30f760c7c1da8e3f016e397caa655658bae17642ea85f301ba09f48ea882b06be4d0c726555fa5ae3994726542b8ae215cca15430b8bae176418594d0aab70d04137554f85420992a8dc35506be3a540a0830ea9f311cc3b5545f9c9a48a60388e648617175c2ec85810ae215bc1858ee309ee13cc35d95672a3a13ac225813b26792dae0ed88458dae0f6a185d45f0616173c4228b6b24521daaa72c7d50ff12dae2ec85d727fa11442c085f3006e0a8413288210ffe1f6c047800929c921165b585d70bb216242ea85f311e6393499280711cca0d541378e950ed6051c18788450ffe539646a94938082059aa2fc34516d50c2e2c0951d08960c2c27e93732acd2f9636b856c861754742678b6b0bae17642c085f31e2614040af834b08e61dac18582a10bea4ff433481a90dae) (ReplayFast.packedGroup 6 0x3afa3bdc0ab0be6053403180dd08e609f46c1834d09ee002c415835f1cbe39e438687930f0a1ca43bd8e2b1c4e359c29484fd1c651dee38885b70616011414f876baade5252386c5b71ba238bc7888ebd1cbe011414f8ef5091a102c43f8823241e0b1c1da8e7c883b1e4c2f987850e52360c20e8dd11c5e3af414f857329ba13140968d9e883b10743888e131b7d10762b88d3b0a0a384c6e6406380c61072385c3350639107620e814d0b6e02ac6c1870b1d3a050499e832306524b54717470b80161074038814d0156360c2db8043081a21dc3e08875247615bc2b994610d7a2f0c77f8e2f0286093499e832306563af43b5835f1cca1c24143831d0636167ca5682d3004a0ed4244825f1cfa237c77a45258286050474c4063883a02040a680ab1b0616dc021840d10f622dc43f880110ea220409b80630a4907760a083292679018e005814d008602ac6c185b7081a21fc400841d0a0a0774284852100c507760b58163064604ec0a092d50e163a6471586bd063a0cac1af8eb880c705340558d830b6e010c20688770f820c2c30087ad083a21d4440815f001615bc11e81dd042a018c46684a701f21c342b0855715821b5c55f470d8afa1c3446188bb0a61077611e808102be07742be88c3119222ec3f781210e1a06f4299877b0f991c3611782210ade29c40d8837d123a2a9a0eec23d02be08bc2b882210ade15440f085610aae140420192cf0e16005c09d870d0a164cf455f81b103ba0d246b483291ad91c362b786d715822a6c694452581560c2c2b8856f084a149400480630e1a1c440b1823d0f8e1fd62af85571a951f1e2b8891d0afa23243f7812115491c2e2b8856f0d771aec275450b80e2557220ec15f044208bc0d780ab082e17cc233814d1b0616dc021840d10fe1f74400887500161e142b887930ade15cc5a58b4d169225443e3870b083a04ec0a181411dfe3a64a3686bd0e521b7c700441d883a0fdc0b18ad70f7608f40de8475114e35c46cf8eff0116142c06787f4914f14242828d6f24b214c2385c15f044208bc0d7856f169a15c45a58043081a21fc40084ef0d7613ac784813b0e151f1e0af85710ade15442ab850102c61aec09d84ea829b02ac6c18417045e15c4110856f0be63b4c453815f029a119c0d78b4b169a1414a368ed10dae13bc5a985551da9053645385710ade1f1c76886bb09d6053478c8e1e829b009409d8017001616e402088b902ce1ff440f8267115605346e148ab8082009409d8deb058a3b74a2e8e6e8f8f229c76980ab0a0a3c6470f88b90f8e16e40a180410ae237aca5d81671dba0a7c3fb876d1d5e22a41a284db199633a4121855527c51f1e4538f191c3e370c45c8573025a132402085b90286002c05583f70616059c3fe881f0d46099c3e38edc914f3b4c0558d830016105c2f980dd08e609f46e18e1f09ee3b4428284fd1daa22ac4538466915715c42b78d390a52397c76648a780ce3b4c3c285710f2617cc0d487291d5e1c4414f8c4e908f1af437447c78286093416582c71b8639bc05e82dd07ca0aec31283a9076a3a4435a8329108d1cc635a8cac8ddb17441a7826a8d5b1724a57452f8ba2554a252c32b04c9019e0238066867f0d141d3406780e2375a005ce57015608bc2b882210be6111400580671c960cfc0af88d5035e2d2c28284f31ca50cfe2b8856f0ae6037413e8db709ea397c7298e4f0a0a34dc69c846b1a5d019e0558445061617cc2db84a500ce0374239827d1b6e383c126833f09ee394a19fc3f70a0a103443a88811152548c212881300c21ad46bf8e43067e381a033c5f3094a16dc00580ab088a35ac1fb830b0ae215cc206887510fe21ec44088a9100222dc2978e5b0d5a13bc729850509b628cc69b842515ae019c222816323c61c340de823d0f9a229a356c5710ade050c0a08e532aae390a297c0ab088a002c2b8856f0a5e34e42a98d2e8a5f17cc25280ab088a16dc206887f100215c42b785051ca6100c9678e4302821ab499e8323065209a4707400b815611142b8856f0be62dac72585b70016100c9678e43094a103443f880109ee09f42778e5b028214bc356cdb703c2058a297c56f001615c420192cf1c8602ac2228b6b1c9616dc2f984a5081a13dc13e86bb09d6050420b8467004a005c43f8801025a52a40b144a5808601142398e0e80172dac72585b7015611141858e530a0a002c45587c7110621ec21280010819002e0558e530a0a17cc4768e4f001636dc06e814309ba136c35687310a5e02ac4768e4f061611145b58e4b0b6e17cc06e803b0dda21d4440841f094a1094031806710ee1f04247841708ce35ac2b9956d0ae20c2c34284c10c022acc3868241261d002e055850516d6392c2db85f311da393c222830b001612347318eed10ea1034021834c801702ac20b85f316d6119c09685051c9616dc4768e4f088a35ac1fb830b0ae215cc203887510ee220492087c1084a107ca91800b000e019c03184a5102611e435687310a5e132455986850482180410b870d11a52dae5b584f91cb52dae4768e4f08c213fc055822f0ae208842b781af09e6394c282852916cd23b605584450be62dacaa58e630b6a13e447645938b261372476ce5d1c7e552c73186291cbe36dc16480b101ba00ec725849b11d92dae2f98e5f1b6e037472d8e5d1c7e))))) (q (q (q (ReplayFast.packedGroup 6 0x558a414d3530af91c3695f870c8a1b20a4a7c44ad8a1a12b2a95c7d50f7d4ce62af9338a3831eb42bb4f81a3823e02a91c44f08924352a8fd211200e3fec2468ffeaa3b3e7c7c884951e59103e246840eaa3700dc709844900c249caa8ac8dd104a53e2a83c19b06f1392672488188147007c05151eb9f3e477422191ea8237488c08d54f98bba54caa7bc84f06b953268fd903b091e4772a39c15728e5499611d88fa841b00f418494c9241d07b6932847883d707ac10681eca9d7010490754dd89c2523aa68c561289a4e0473154bb8ac2513495f81eca71f1e8c9c75427a84e101aa5cc0790519517e05d945ea96f43847e6848f21e952b63d49342a953192468f54a783ae0f1a878d0f121ea43842459100a92b01f495c5483a596024aa1fc079287d3e1e02f92e89f033e5c7c38f80a8e70edc18f54718f3e1c5a053c015003a029a72cc0131cb151b62908afe81df004c077545f83ea039aa23c48d11e120a64148889252150fe1b2828ca81b5034a1f8f3f087e3d02a1fc447089a43529bcc24326f150ae25a807d086d03be05d81f501dd50367a290db088643929ffc38715e94ff61dd82c0a7f3148c57c53f38486148c9bc53e3841203b29e9c449089e47129bcc7b126db4fcc9c5534982aa13aa9a1c523111f223c2bf47198de21c62878d0f121ba124486b50f1891a125c87852e980724ba222ec45d00e654aa976c46501514ba604692cb11e14b3e9a4857ea557232446d868aa5174a2c86b84951f7d4a2e24d848d1f854a1e05e80eaa4b7054c18e5259808e03aa924c073086d48a6a9c840aa3ab007415f4deb807a37aa776c2c925553b8e02195609d870a5ca754ec1891a54fa74bc55528e139ce020925a9cc71e84a394e57a94e4922492c3eb12492f862ef8be0959f055c5674e538b72553a727c03d2a3d129602084a4914717244514e4d807e5582031c5b700c5390e1f3928a9b4b0d2c6d24e3f8bb254da714c03f1d85337608093fe8387070c66e4db38b7e36ca6b8c2c91ae1384e01b92869c0f0a6c7144dbd808a36f26fcc23b27a5244e1fa891292230fd448848df84a2237a6ebc04b108536de0af84729b6701142054d7f84b609646bac3d307b6072c1e348ab8b7e22aa6b8c0b10c520aba6b7c537090d35b6382943e9ad7177c2f0879c9ad31794a974d3b8ace34ea6b3c6f106b5352e2be9447095934ee2708d068eab1d54a264d07839a152a678c07b086933a6111821b04152f8631785c10b612dae2f3843680ef01dc11a4b4981f212a2597c28f052a0a447604ad7a6460a340c7936c959f08a41138abf8d820c7a4aec25707fe17bc95d495b92b625742d84aa78e123ada236c52108d92a6e17d832e946719ec2d8491d8f6224724a8c6490f421a42476c0f90cda12b246ac685099522e6063853d090d22ae0228cf08feb154c9c647c7847a079a3b5c24129051c3611e81e888db1ea48e5414d9102204c2368ea280c711049bc400b81560fdc11082290ade15cc2f9800b09e6018c0a68dd11dfe037401d815f09f2082c78481e1083a1c3477a8e5d0906552c73e80ad1e220944164849d01c22f5c5e995430fbd1c36294849317ad053600584f3029a1c3427c8f008e1b02ac28285f3061602ac0058063088a05342e7822f0ae2088411484f909fe09f4105876b0e1a53c40d78ace8ed708bc2b8822129e206bc5ab470d9ba600ec06a870d29e2368a386c061084a37e4045414d8156018c0058221045215440a6850509fe082c2c9c41d0ae215bc3fa441d8ae215bc5ea855317c105362a88063001613cc2e78221045217cc6e680dd02be082c0af81e1045e08842b794f1165d018e00585cf29e2002c2e784f300c602ac27c84ff029a107411782210ade06bc2c98b591caa1b5c359c55516bd164e00580ab09e613e403184ff0b26173c0a68e5f1de212443588f04883b08bc2b882210ade53c420e45938b9e13cc27c84ff029a1414a7884ff045e15c4110856f083b06bc5ab855316cd053672f822f0ae208842b785731e023bdc28294f1035e2d5c5b3846b16c1018e00584f31dfe13fc27c8f090b9e018c3588f1080c7397c77a8529045e08842b7849129e206bc5ac400b81560fdc185856f0ae617cc6c1814d0b6e018c06e847304fa0d3427b870d001637447178f111dfe3a7412680450d6a10744098875081612349628ef4883b18943138d071de9002e38685f300c609f427b847301ba05342db80ab1b06002c6dd8dcd1b661ad40a38505008a3662005c70d0be6018c13e84f70156360c1a68473029a16dc00583f7082e0c2c20e84671cbe164c1268045081a21d443b88a90f821acc3b5829f1d723ad47458ec50c4e53da3b5c4f70616525438884fd1d723ad47458e971d7d164e1fb8e171c5638ec71382530a0a1ad40a386270b2510762f980dd08e609f40558d8300160fdc20e93f90f8e385c715876b0a0a1ad40a38d74914f22a426e47c78b6e0114206887510fe22a43ee94b71b36361c3bdc50529551dae4888d7a8e1b17cc031827d0156360c1a6847301ba0534005882b1cf20d7c386877b0b6e0c2c6d98dbf008a0a7c388876a8ef702ac6c1814d0be6018c06e8473069a09f473c800b10560d7c27b870d0b6e0c2c72f877b1c363ae47628eb5008a1414313848d081a21d44409241084a001c23c852909fa) (q (ReplayFast.packedGroup 6 0x4c9499380a5032209240d8400582d600140b255ff8b82167c318871f0c3553a6a74826099731eb465c468b88d619b43d086470ab21cb434588fd10ca229429a95f7842a12aaaf5c143028245caaf2c4b1249557663d687a31a5555862fe868ea98f00d4a634ec3806a3b0a34bc6972bc94bd62df95d8867b0cf497a55398dfa558266ac67119a9394e01b8e529c9f16f472755078e7254e2271c6fd09c552563829506a82317bca4a4cff87d6504267ac6830cee0bba627d5eb19ea313c68e4cf5870a0e4467f4c4f871233da5b5d5f716d60e241c88cf49867313c6194cfda36a433414a911696d733f41c28d10896b12d45b555fdabfa0a7c14c90a4abfb43ec1489126a8db51b458253b195ca2d741c88b38a15b0b2c856457b8f5215ea853c299053e429a88cd11923720a5486745118a2213aa857c04727613f867f082cb059242ba7f0cfe1058e3efa153c2a7105a21aaafdc6370901458688191612075577e0398b6aabab01c4aea4b7d8b7e01145be515dab922b8a4f4c9e922b9470679d8e6889b31eb426c91c09e8f3d1caef82a1052644aaafcc6f10e2917a62f48288a66f18b499b88dea74f1eb49d38690abef308c61c838718314aae577852115d1441e3d692ab0af942d63138629226d3cee78f90b51e76441aafac91d190957ce48e8c22abe316e4224806104c93c7679682991e3957be0bf81b2abdb2fcc600838717dd57ae6218c25070e306a7accf5921a657ac7a54f59abda57ac1488f58abdb3dec149911cabd70a7414b90aaa27f434c80382c5227d42d616590b4ab8f3e5c7a982951e893cee16495e09e3f3cec78f50b58526571a4f4c9e9216a0b247e355e9923a2fcaaeec91d18493cee16482cb1e7545768ae9035058a43f2734ce69225a440c1498f9e9cd339a47a582951eb139a615095dc99c739a467153afa6f22fca7aacf2508823cb2734d3ab275d02de05b8e689e8f3d547a382951f35579e7e582931fb557962e59574abc73c7414a8f2cabc33f2c14d8fb6abbf43fc14d90a6a82b3a9c2df80452829428e879829b21455776855829b2205428602f806121413d5e1c8838918f53ce68548f4d1e923ce414c8f3c9e9b3d3414f82911ead3d367a68f78a15357741518297053a42a2aeed5db213a0a6c86855db85420a4c88d55d98b7616dc88155d78b7216f42df91dcabab17a495c4f4d852a3d329fbc29527ed137e030921c8007000c26f55c585265712ae9d0df213e0a6c79f55d18b821872ae7cf75219a0a4c88b55cd87223422619cc390a4230ca627c523189d572e88b91b505363dd2ae4c52315dd441e883829b0542426a883d0b90526441a78fcf1f058e3c6a594c3871651571e1638fcea2c30b148b0552d9e5e54b47a555c580be09924f4c2c713d149ce2de8265806e49cc132548391e200e4a4153bf85964efaae1cf5b058e3cf2ae0d135058e43129ffd3ff160956fe8de82cb21a13fa63d6864b1fd156f624795bb8b7e527a9d2d3a50d1d56e6221901cab6f090cab8c7b10afe4a9c986468d8f5e1a349d58ce2841b0b1410653af8f5e1a429c0d39b0ad9473e2e4884691af138cab8446d8f521484967846c90c7088c11580cb2441215e31b84b109010f861f086f107060bec46b885710c6084e6b38213076140460e68cc2923709049d74159a022056448d849d0932473a989d38126254ebe06a855f275d472e034828090ab2004473483d907a2152484c909239556d6121857ea6731ec499c411b823615f2447c7a90dde148444755b383fe092aad8c177264153f6a7e8a72ab5f0904a5655ad886201faad5d2cd1cf21402ad4d019089240caad3c4412a0956968d291b5088246728c8d09521fe0ca48c855a3a37a401424d91a0ab431ebc1f7559f8aae3462acecb750a422da2acdc48f210d566635e831cab2f041403f559589ca1462564c243047a2b22ac9cd6d23f128e62f38432832f04140cb807e946b28e42918521146928e6529851f1471564629185211a19563e31b8484a5eb1af497a558d817602e411a558b8c720afaac4c2fb286d313e28f8c4eab0f031411a416fa44205bc0175585889e3ca2ac1c015057d560600e843699b715742aa8cdaaaf7100ca478a5a935f18e415e49ad935e26b42d8542b84ea51fa964c5e72855177e2ef861c82df05bc0d647998f321e2c3cb8791269a4b2412c825b2af555fe1bb8375032e4ae2abdd57b06f555f62798466aaf7088c1e35579809e0612a51d4a30e5e243c3a755778bbe186a430d48703762182abac62f0cc555ce01b92731c2528ce33f8a32aae355a42d8556fa36e467424d9000aadb05fc334556988060ffc28a46c784b6100c36385b0927f24f449f85b0937f26f44df85b0aacb06441cc9318995f148c28f8caeaac743a422190de8bf317e42ff8bfe89c7138c980556189c61452954c2430f621574954955f871623ea2bbc7a30aed554e0e6820a8e2f1ea438b554f847a29e299cc243267115de2ae85768eef064c9cd47178aee231c462890511b21c5c3bb93128e1b1c342bc554d893a403aa07c0c1057d070e0e1940f19b912b6080818b0959203639681bd0e9e20340f344ad88321bcc256554390a60d6aa9fcaf7071a2bcaa9cc569279d4afe37892beaa6f1ea42bf553381aa2e62a97c31324e94d4e0cd837a8eab15843aa52bf87c6) (ReplayFast.packedGroup 6 0x374c7328001270a0792000ccb11daa2124185860511ba239c4408823241e384c00080411b46380c47984f51dce3c0421285051e1139960b28573087a23aa72dc16519624e1476a4dd382ca32c476a93850ff532c60b288490b7e32c46d194611ba61a147328ea111e2527c43c82930f96396c3508f152962194c740862507c93a862b78573258a3bdc34f848d1e2939966e986851962368ca3085bf109207943fd830b29fe384a6e9c1650ae63a1a658c5bf008a05944248cb103ca1fec185920f10361f046e986050d0a15cc09684c89ba710f42208e771dcd32c60b28573025a1194b3241659962368c0b287fb08ca32c45f18da282cb32c46d1856f0ae63afc76a81651dee12042cb94f082cb32c46d18ebf1daa05942dc922f03c905966e980b31962368c75f8ed5007a2124126920f103222a441088f31dce0fdc2798f011e121414a38815f07c21f2426e805d00d21ad42318e5b1d42179473281649d7f374c01e88490b7e483c410887d1c9a3bdc489954b1e2936c635384c8996332c46abc5710ae6017c0308ef89963374c01e824d0ae632c46ab8ef707f202cc24784951daa3c5427f86a31c06130c1f0843d08be114c3df87fb1dce1f546e24d57807a15bc2b9954b0902358c2418f150b3e165c7808015015a00742de849b25ae0fec6ab8ed51dce222c20a845f1e1207946b4c505297d32c66e98db11dee397474080b119623b542798f0107f635a26d8cdd307f202cc6588ed51ad335a41f094709ad300f4424824d0ae61f243e188210fc2384c06f811703ca1a9c22f84ca9aaf212412688230022483c1f0814705260a747018ea11cb63bac75f4cb1909216fca308db1293d21261268cb11daa0fd402285bf290e355c6d188491dee4fd4a238dd32cc60374059848f07c223c46b4937ea88f4fd44248ef71aae368ca438cb11daa16fc02286b11e2a511c43f87dd1ad2023c6ab8da31b630a4c14e84631cb63afc2f286a7256935a602e805f08c635a472d48499cba3a0416388491b623c526abc5732cce3b9c2b88d56accf4fd4b33846303ca0a54185948719623b542df966b1b6621d443b88250f8253e430282d30d0a59b609b82f0acd7397477b848f1ba659a605e927aaccf11942b996631ba604b4b32c6a70995598e2e182cb058a3c54740876d0d3e224aa43ccb11daa10f4a308da31cee3b9c21f8f08a8c310f42b88573089e110c0f281d51dcd32c62e794611ba60b2c1628f1519623a02a30c4f31e02173c1178571044215bc72f80531dee3c2420a94f109fe114c70181af1dce51842828b6708d62d5aa38c4ff1c0551862798f011e12057c1178571044215cc28281af16c14fd674082c7058a39266e986b11e2921562e086a10cc12126163876d1e290f860a1814107c11fee0f2829508c50f8675094611e010ebe3d286492c4205aa1acc04500864102196c5b90542384c9fa8e148427392490741bf87060bec378872f0f3e084c4248903121e2a6c19687150e9e1d3402085b506b2217ca4383b1075e06fc31482c707c21a1c0b187fb0f96157432943598e5e1e7c17d83830426243c3a6874f0de2240c38a85b510922a6ca38832d0082214c1ac8d67052a17640c483e10d0e1584291816310aa1812109c84f10b6084ab30c6f90a29597e36d86cb0b6159761f586810f39596e1a8834503614f0e11e93c2acb30ce493a41d58bc610ca0e8c1d503a122de02388b6acaf064cb23c245035d153639e96470a9959562708548952f1d3c9f08a96aca71cf42d8847b0a99594637c92deac8f10042e4964683a30744017564f873606caa9cc4e12a7251a428b87890e02088c0cc85b108fe153ab26c2250a9d33060eb8cc08e7b1cf43a085b0ac97542421056498bc21bf42d856478c6616c2b22c0bf24f5590e05f80eaac8335c416982f0a7334e6420648b7817e00ba443c8b7110d0ac614f84a482a3054401740b5a47602d415881bf0f7558fe35a830eac7b025498c44798c4e11e2b1dc033011958de40c9636ac73222c44088232c6f2374709864b2a09098e02f8262907f040441f533784a24cdab1ac04b00e20292b19c3e90df61e7296dc0c925b5558e03e9632aa67006401380eaa28f45048a384491eb940668079019088240caa91c0d72a653d067a095232ac558ce2f784369e833d2479f84411e8158c60438a66ac5f1c0428d544f877a513ab16c59f0b2e187ab15c6c106351b0e84b90870916423a35fc6c30d7e1e72b14c5cb0829589e1a09250a73f179414646b98d721adc3ce4909847e1eac48483ee83d308e406981e883031cec1e3417382e606049b14ebd82024e7a75dcebd1d7608d2b12c80710d20fb29b6c7af04864db2b11c6f70dea16c2b10c7790e9932de11f8cb6ac3f0e649ee561d8c3254f265bccb702410bf617e835aac37116cb0056198ee2082ab0bc3e9074a241c5978e189e170a3c71682951e15024e37c851a8123024c0008090ac2b32141c88c9aac2710cc51c96118bd61e72b07d2fb041505d60ba816d07d64d8c11a81c91169583612b82e8ac174c541745609a7d60dea35dc6bb0a01581e11f8c1c907f19c4a4c883f05b5581665b811ea7ab4f5409156038cda05aab00c07301494c9e31d84809a9b3134a4c883f914a20fa4f5cd4d2619118e00581e482d71ebc4f5920882cb17940388463009a))) (q (ReplayFast.packedGroup 6 0x8c46e78003270a056a118c3eb07ba39ec058827b1c5a00f41d68f0f05960eac11888210fca036c08b83e7001a0d4c2de881d0f960bcc34282790ca108c613d8e2d075a3c3c006828f045a08c410f822707d2393c1488f0b1d761c941cf43dd875a3c3c13d8e2d059600f42de8353075600341f383eb2a063bcc1e980b3092a1d24a0443ad801a36421d5c00d07ce29a21a9c3e707d618a43138e7b2a063bca13dc003267e056a0b4c00309f2056a006c351001a373c1a78e2d04f63c3c9f28e7b058a05a213dc34f1c5a00346e782cb02d100360068169868a08b4118821f044e0fa475d81b10dbe2692006d4c31cf60d3c71682c72a15000e14783f500063c3c00693e51cf605a401f80b106a637f41d58323075a3a6c0a0890304f50eb6a8b800c8757000c7878169019a0d4c1f3821f044e0f44b0c83d286a7000c7878353001909ee98f8d9c82d3000c787800d2712373a006c40502d2373c0f18351001905a60018f0f0eda05a419194c482d338b40018f0f27ca39ec16285bf008a099c410887d1c9a1db42e48d811de500361f394d2800710141f383e900063a6ca8b81690d7a38b424d831b05960c8c4554003a9aa000c73d86290b760fd41478dcf093600fc16480b111de38b400681db299a1f7c3f2923b104239fc6b8827b04cd00360018e7b1b9e23bc71680b1059200fc24d86290b760fd4147822d07ce08c41ee821f044e0f8491d8e7f1ae20eac1d682d505ae09ec93f93c5104220743a487e510fa1f2c1ea80e101be102c329834504721e843f98ebb06ae003213dc24f06060c04409827b0f750f861f3881911d2099c6d383e091df373c01f849b000639ec2dd88ef03b60f9c1a783d091df0b241f394cd0fce23bc1a783e104f31d241e9400387d60f9ca818ef3091a16ec1fa828f049e0fa4a618dcf007e02cc0018dfd02823634728876f1e0e07845d48bbb1c9a09e49bf4d8d87d60f9ca818ef32986373c0018dfd045a08c410f822703b6082c3b78d8d1d76374c16583d3069e38b26e9c327028202cc01f848d01c21f8c3fe81609b1b1dbc1f3942c80073bcc6c68f0709ee3bf429480029b8316842cc861e9b4715c4a004d658d820c82204c48f081108462df8e2882a301240a8412385ba4bcc1f2411d823a08440914d57843e08b40d74cbd81f250d447645358afa507429a4cb1889e3b7a63cc289050e167c8ea4c69a74a4e32630c2bb0182561a62fc3912715317650d8a19005d255e4ab8955005d30565ae838d16252fc60a3963e934f1e44aea83788ccf16ac2ce8666934b4ffc57b499f8b7e16e48d0465f8b82203c32f481787222d02407c59f0b2e186a2edc5a50b3a186a187c5a90b36197a182c2592c19098692f8cf8841b35b4a089494828b1bec1bb40659fc2452487082c52029016602c85d30829003601e8261103248ec6b882d50c5216f440e87cb10822094411824f041a52c411c87a1028a0a0400680651962203a0a2c5890bb60c3c4698145042d09de14a8e7282b71bb470e89a704ee056c4d2926d007a267c6f78817051e0fa41948bf1060a319a4cfc6ed1c3a269401e926d04ee056c4d3828f07ce0fa4a208e8f17e20c1463383251d5a36945f74305849e0c1417d827504f2267ca744bf187d20fac62e82fb18bd269613b815b0dda0f9c6e094d303c509de3768e1d197a3704a618e6d058e54820adc6ed02b60d440f1415b86461bb470e83eb007a056c93f82671db65384741415b82b63a3c13b81411bde0fa45f886ed1c3a0a3c1a18ead05222fba13bc8190dda387401e926d07d22fc44d283eb18be0a3c12787bb04ee2fba5f8c15b1d1e0a3c1ab8e9e82b7549c1f4832317e22fbc1f483e702b63b3c0a181690dda387414783eb18292fc61f483e702b63b3c0a181690dda387414783eb17e2305614a82ef1dae1a846f58eda97e30fa41f3815b1d9e0fec3768e1d051e05a401e926d0286093c1f5826110321eec13c8bea934f1bb470e828f049e0f9c1f483eb182a2fc46f781e3008249b465e8c61134e09d413c8c690646098440c87bb0282050c747815b1d9d31a63768bf103c632f46f78e1d07ce31a4194881697e3305414783e707d631e4630827517e131e614783e7197a37040b482031d1e0f441ab83431d59305637683e707d231e465e816903c630547474cbd8dda387406682cb2a224f9476d4c1587d20f9c3768e1d051e32f41a18ead0522305265ec3e907ce31e43768e1d197a0f4419282031d5a370474482cb1db532c6357930e959f1a9c1774903849e017c9e048f38b7a4a24727471983220fa43ce871927b91fee0c883e90e0a52543ce871986f60e5c1e18ace895b19c4256420f8a461ea42ff838904ea1c649a18903041e53da1f0c6290cad09be02a8842800309bc76a87fb03ca3c0c1378ed5000238cc3fd8473008607942db840d11e621d4231826f1daa15bc2b983e1015a120c77b848f091a3922479c8f31962368a1f0c26f1daa000471987fb08e6010c1f083f5049e1eec6b280691dcd32c60008f191c6523ce1378ed50ff60794231829b29212126069921c8ff70004719925100020d3c719426f80024cfc7194165864609ba000c5730002130c21e8e5b0ff607940008cb11daa21242b984610992368c08b8d572ae5000600085bd0b723c5435081e480031a140b28cb11daa) (q (ReplayFast.packedGroup 6 0x176402f829b01a34c6c30240a787ba1a9c0088081082e119a008c49b07ba12548b8813d0b6a034400a80c9225e0b2426a9175002212d48b784450272131426684a30d0a029c7b48ea31116220441188dd1c26181485e82a31956458a053c49b07ba004409c813d22ea12548b880d1096a45bc22280c9225e0b24053824509af548c54744b5895e04e4262401187ba126c24a917101a2030c063801d02b63a4424e9177046a00448b784af096a143421b85130b3e120429d879d0d52130a008c3dd0936004488587bf1ed245d409e849d22ee105c27791730a0a135a008c3dd093645d409e87bf1ed2114424a917101a2031c061815b1d2208d400a8273084e45bc41f90bd00220a8c8b19357287d00461ee849b0f7e3da424a9171084e45bc0309175027a114401980112a1a20ca008c49b07ba04f424a917101a2032489791750f7e3da4213916f00c20fdc13984510066031c061815b1d2208d426a862904a2009400e80ad0b6a325c6ce89031d4630c414385a11116220c23e819b09d600446e98814907f16d415096392c6e3a8c91d8c968f7f0f7424d849522e20344063815b1d22005409b93a88a1b12bc67840a7814e034226ac5d90bae442c213916e81a30f7424d80d11ed204f48ba845109aa442c14d849522e212748bb850d225e0b245fa44d789360f74228829b006645bca5f888b0fba3712068c137098a126c1ee8137092a45c424e9177027a135488584a3095e45bc03484ef1b4e20fc24a849b07ba45c424e91770a7a088c8b984d5221645bc03483f7027a143489786290162176412785b5110620548ba8517088a141469c8aad09ae03443df4da787ba126c26a910b092a45c4257916f00d212cc2518137093a45dc09e850d225e02c412780a907ee056c748926120c600ecaf587bf110620fe466844522e9143631f924b1c7a35bc251916f027e45cc169883f1ed245d422285050a1a0a5478c90bc907f3a8c922827e89ab0f7424d849522e2109c8b78273093a45dc408813d02b63a4441f859f264622e424286a9094612cc2668117027204dc11a920d1ed211240308ea309aa222c41987dd1b3a58ec14382a306ca458a41fc13d07ba126c24a9171084e45bc2eb83f704e616d40ad8e91093a45dc6d388332476206426a8f6927b604dc054963505a60b8c16e90bd225e393c93f8eed053e0c8c35591630ede06ac992935f03221ba42cb88b90469135644485d707ee16d424e849b07ba45dc24a91710066018475194bf094620fc9258483225e14dc12880b11dda45cc26a87c89b4f09cc24a849b07ba45c46ce92b905124f6c02e801f1ed2325c6d3813f225d369e1ee849b092a45c4213916f027a3a8c4458823110600cc22485d707ee095c2da849d22ee094416480b10c52384c3df8815217a1aac6d38dcf1ba635b42754dd3a2e6147426a84d71a71373e355840108f617442d84da7890614dc8b9851d09aa34da64bc49509360f748b884a3107e492c64b4d9d87ba126c16982dd192f35c4897413d89360f748bc813d2216179435385c30c39240e24a849b07ba45c400e80c9257244bc42ec2d31ae1204631d853b090d109e2579562827b0f7424d849522e204f42598da70252131a09ec3dd0936240c831849d22ee12548b88d9d22de17740348dcf094604f4897863f01924b6c6b785272bd645cc8ba85051c12109a09fc0c90c7e0afa09ec49b07ba45e4353849b07ba12548b88dcf096209cc15482e9094636748b780690bba04f44198889027d04f624d83dd093a45dc4819063007636748b78dcf094602c424a9171096209cc15482e910220b2473f8d7105aa04f2408c0690bba0fdc12787bf110604fe211966d027e3da209ed5eb0a6e59b42668f69094601a42ee803b022e04f406d87df1102108c09fc44722e904f609e813f1d1a077c408885d22ea4a7c2238c969b9f0f7424d8d9d22de01a42ee83f7049e240c831803b1d1a12548b8924b225e0b24058862922ea369c2638117026e3da4223808b0fa61f5c91d8881016a1eec3f08d71084604f406d82d505ae077c3e84da787ba126c35391789b3b0f7424d9179092a45c42578e449b23030c25984829b1b0a4c7274d818a764c9a534c6a70c41240e24d83dd093a13f48bb43dd87ba127427f84f920d123be6f184af082a004c00a8b35086d1fce2e7841487bb13e41ee4591803a005493743dd87ba005424e85cf09e610543f9918d0b2246221eec4f307ba127427c918887bb0f7424e84f923190f7647783dd0b2e167c24a849d0b22105400983ad120610dc25784f923090eb60a183fb0076018422383ac8b23050c1fd803b087a114c4818061075b14141d685910b12109444588010fba00440b180cf0115240e27c9180875b050c01d80610a0a13741d688b291df12741ee859709f21fcea788f6a87bb13e41ee43e18d4e13321eec49d07ba13cc8c443dd8b9e125424e814309f24614243848529e2149c25184af1ed646048c68061088e1414b2584da875b20043ee816301aa022a1d5c8811d450d4e2518ea284f708ac10e809d02fa06ba13cc6fb2c3d08c691a847882d308fc06993d4801b0a84a8d400384f609e478581691e0e0eb47878e2d0462373ca618e7b058e000c0ad80530b7a00341f383d107a6080c3a48dfd0082483c40e87cb249a3bcc05f928e84f3) (ReplayFast.packedGroup 6 0x10ea267ca85070e2a0a25ac5bf19e511fe01f80b101be1f7c3f3923b10fe0abc2c1840a88434b3493a441f83261be428c43dd847a155c2be43ad8c96157c9d342f581f22d9216bc389197d0b56120953684c30644a5c4251a6ea00120efcaf914ca021c56c41498e0a4d4a09ec743078d02d617d944528fa50da053c05f09a90046008843d09360f7424a9171016a45e40ef8f6908b645d48b785d704a245cc2828149014e109420f800909461204293813d1166136a09ec011087a0f7424d81df1ed2116c8b780b522f2175c8ba825122e61414053841f05aa20d464b40a787ba126c16a910b04c2029c0ad8e91092a45c409e80c3046a00540ef8f692656222c41a81371b3a02840c8828685ab0984053849b07ba056c748849522e204f40618235002a00440ef8f6908b645bc8ba825122e6141421e82f4827b052413083dd093600440ef8f6908b645bc8ba825122e6141405a91790bae029c21e815b1d2212548b88485094612cc20f82351116220441188dd027a442c16a804b217a0a54727413d802210f41ee849b03be3da422d916f016a45e42eb917504a245cc282849522e2052424284a3083e222c41a84bd097604f20a4c3dd0936004421e81df1ed245d405a917908b645bc12891730a0a175c24a91710b3e18fc89781490a4e0b5c88593db05a635c441988891162109400484da85af125424d83dd22e2052423f847b0c7e44bc1648011087a077c7b49175016a45e422d916f093a45dc09b86508293125424d83dd22e2167c0ad80a703be3da474882612656004422d916f22ea09448b98505087a364411a81490906005416b910b05eb4a4491f82d485af4c940c8955c85ab126c1ee815b014e077c7b48e9104c24cac05a91790022116c8b785d722ea16d421e953522c604dc0d180a082930f7424d849522e218fc89781df1ed2004422d916f22ea09448b98505016a45e42eb843d029109861ee849b002210f40ef8f6922ea02d48bc845b22de09448b985050bae12748bb849522e214f406392db090644bc0a4c4a3097612f40a4841e84a3126c1ee849d09de45da0efc0b5014e004424d83dd02b63a4424e9177092a45c404081df22e614dc6c8815508ce12bc2418481018e169c288823483bf0f7405a80810022119c1ee849b07f6133c01980b522f2004421e849d22ee12548b88e3d095e44bc0a282510162442c14d805f03be1eecaf584fd20c5077e3e9808e828b09849b240b587ba126c00884651ed245d422c916f092a45c424e9177016a18fc0648d6f22e60eb4831924b094610f403085050842222c41184bb102257943df93872216363485e40b587ba126c24e9177092a45c489786a7016a045c0a281df0a6e215c6c882e905e9077e1ee849b002211648b7912f028a442c2ee80b5022e1a9c2328f6900c245d421e91730a0a10940a4c88b106a59020a2c49b07ba1a9c0588251002211648b783f708ca3da40308033014e056c748849d22ee12548b88149106622243ed87c90276077c17281450a761efa0a2c5e50d4e11648b784651ed201848ba843d028a4a6ca5c801d0906121c25185a7101e1084049850509d645ca0a2ce9102b61a9c0ef82e505c6179422c916f08ca3da4030843d028a19648b1808f053a42f42e3861b05aa005442142d59022495a0a2c235018e22e4408880f0e3e05120efc5e5262e4ae400e807900ea204411a853d1172215c40796330e4e05120a4c0b5022e1a9c09ecd9d05e102d631480b1059209441ee849b002211648b783f708ca3da4030803322ea10f4746849d22ee12548b885130fa61f5c91d8881016a1eec3f08d711cfe04ec06d82d30752076c0a4910b192e179498b84b5084235b4abf85050dfe04f48b94149996a4a4416a82d72932142428287d11142077c0a444b5814e126c1ee815b1d2212748bb849522e2179432c8903096a4ae2289c49b07ba004422c916f08ca3da40308033087a022a25ac075046a14f40ec413d8a6e13aa053c13d07ba126c25a910b00fa45bc0388f69014e144a3dfc15b1d22170c92b9344827b126c1ee8139002210f424a91710f7e45bc22d8459095e3da48bc84c9006616d4342813c8f7f09cc25a849b07ba04e424e9177043a086c008841700fe0264100824a8ca3132424184852b1e1a1435485370c4a19448b944b587ba126c00884b51ed2116c8b78815221601a423291790bae16d48ba8139087a1efc25184bb0846222c44087cf11ba54d48b181ab01420bd402582d3217a0a54a7c47bf87ba126c40a910b002212d47b4846522f2116c8b79175027212748bb843d092a45c492584c9225e1a1434e86a9059218a43df86518bae16d40ad8e910a0a4a4435c888511021f2c46e86512a0a18043a4829505321c2485e928122c520561ee849b027200440ad8e91093a45dc24a9171102a0bd495c84bb0d52167c991853b090120561ee849b096a3da4008845b22de11948bc85d70b6a45d409c849d22ee10f46ce8833106248ec44487c11032205425184c90d0a1804384871122c60d240d583a7217a0c8c93f48158bae107c28287bf89de45ca25ac4b50a2704e417b450d82720bd226ac297011d12d60198081002210f424d83dd02b63a4424e9177092a45c434286a70d3a12ec35491790b6a029c8b7813d22164d9494d870524be1e7429b9326827b)))) (q (q (ReplayFast.packedGroup 6 0x100ca0a87cf1fce1984163902e931b363428f89e28f9f166c2d4840313ba5054b0e82c5059619848ad43598f9e0d6242ac34506720d623e7c5ad0b360ff42008403068a1ba46c689e310aa14148b98ff50f9e460a42ac3fd07fe10048be916f1fe61f3e24789de86b316a41fe84030f9e26342828359217a3fc48319163007a57aca6c87f70ffa37ac454881f22f613742c282b110aa45e21acc7cf131a00a41ac843f135641848208fa7282a12d416282cb05224164836945d20a126ae21f8401028626ac7dd90c129b24bac20449ab887e16fc99e498d87fa0ffc200917d22de42fc8328ff306b216fc77192eb29b11f3e01483fd07fe100c8b990c322fe3fd48339169087e1f3ca0a8291058a0b2c886913328ba462a4bbc2eb01492546114879c929f1dbc37449318596400247ac4650c3923c635182f6917b0d441ed41eb8b7e393208cc1eb04720462362c5bf0d89226ea35889b23921254807489f8ada33041ec489b891a126c81148978c4e123432947738ede1402073c20301cd188e2df920e8af319bc33689cf192e28fa2b2c5bb0592194c44688f08a5314a46da44d98bba472a187c02900364a3a0e1c30f145e26ac2b2868b1396136450f81c312ee08f43b9894f005a008c014801b0aae15e4461889d19ba317226cc1c312ee08f43b9894f0c461a2c4e584bf1452286c3378fe883871dcc4a78623061e28bc34589cb0802541c51281c3143e12fc5148a1b0cde154c4d5864b09b1070e1878a2f03860f3450041c38d16272c200830f145e541c512802d004600a400d8c5d0aa6070a3b9c623005a008c014801b142e12f462e830f145e1dcc2b2ca250aca28b23b9ca1f061e28bc34589cb0aa611ac66e81c3113e227450088bd11861dcc1e689768ee74ac43b983dc8c471a2c1798023003600b40148c5d061e28bc34589cb126203dc31185510482225c50f84bb142e253c2bc88c90fde15ac4bb80d5023d225e49882410d16272c20084031356035c9f68a830fd20aac44e8a0119ba32fa311c9db0d4638222bbc241023d0c3e1878a1b0c9a26aa187ca1b0aba0c3c51487a30c464e442ae87a30aee15f44a78241142e130449847518482158ea2b857c861f0c3c2a8868b139619bc3d1862325c50c3e342856312ee1d245568a250aaa1d4418781311c111d4634589cb0cde378c49846238802100c3978ce68ac71d242b186a3061d158e44b85630c4612fc5144563847a1e8c50d85630d16272c2008403143e15f446188c5113a201c46c8cdd293228946608a01276a12543a84897847a1e8c50d856303b61d2401483fd00361004201893101d205642be856d118a3304403889b1401188e11e87a31436158c0ed87490d16272c1fe83ff0802100c33786230c8e4b444989107118a12f446c8a170ea22804660856d23d211048ed468b8d1625dc64b8a1f112e08f44d58a1b0abe23d42608a290cda192c9d348f5992e225c17584c28d17225c1758897135638745178a29192e287c2cd85a90cc2091c2008403131a4d8447a8cc10396289450d8cf30c92168c200846b0d163bec87a829f05ba35bc098913e91eb26ac5178a290f4219b45008a1b12a24b9447a8a2511b22ab42a88dce9c3b225c2009507144a26ac64b8a1f05d628a44c693611c52387450d82dd0c9611ac87a915902620b148144e298b3616a43314e1d8802541c51281371436192c235912521ea0a4c7c94cf3a6c228a44d5859b0b5228bc3308649026e33cc5128567155933ce4c68a29005a008c014801b1cd217cc6794e0987fa10040ac8a1a9367192432389b29c071fbc464857c9bfb4dec2be4def86ce0a326f1c241274d374eaf082a12bcd373e32487509b4f05e42804d6f87d60b8ca1f8234965716b42cd83fd0806369c2804a61805a0ff400d84030a021b7c0c24a2d8802100ca77470d81aa08e41ff84010806157c48d90252056406c38687a90f4611ac2828a6114b6295437c946893b700a400d80ea913703549da48979136289451688970f46159451748979262325c50f8a2d0aa2090444b8a230af9225e49888971435226e51685511262090464b8a1f143603e423589db0c8612ac250889781ae26aa255c897113622744648b2b0955276e64b8a1f143611ac49880290b520ff400d8401135603ac4c6936101ae2284814825f058e19344ed8fe529b628ba516ca1b1ade00a400d80eb07fa10043518158944723243f79416929f100c291851f145a253c20f8a229b4f060c3744d9d87fe100c6cac1930a2d363637c95689adf325c2644cf38d16317264bc683192d339e500872d197f33045124c9787fe100408984b896cb1ec4a4092a72c0d2ab60e694389507505c6738c4c9207044c90c48b987325082459c647274d22c6122946291434a2ca5b4889848a554a3b2c39116891d763b2875d0f3922162918b1091070de441fc5eb0e0a3832107c6f1041d20d60dd855f01b24f0a418c23d1053155c4144815902a3f0c01f90d6902b00f4022900a8fc317ac37c8e0c8fbf19dcaef47d78c5e18c43ce46598b7e19623e8c5971b291f3e19584b48f931be4aca47838f221e0c39447bfabae4bd487085b521bd1c9e36486d50b61196602295188ca309140ba81b08b070fac08580c70469144e2f586f9087514462908aa48a13148468b41038212040c24244d58336) (q (ReplayFast.packedGroup 6 0x113c8a641c3a42e400a00dc1c3003656da0f3c39127e5061e12093bb05a903ee2ff83892b5d00b61c393f280532294432846b2bee4f2a011c4750f75006e01683fd0036100c01180291b3a14040af8e850806008c1fe80290a0236340c18b2b005236746c683ff080614741e6921b07fe100c01485172ad2061c3758d8d0a3a079c4fd8669141a0bec07d835a83cf0ffc20180290a2e36740c3851d128e25144a582fb1ace03ee428884b153500a612981e701f6008c2d6859b07fa100c2908029130a14040af817f0dd228b452c81bd06b103fe1c0942a8053079c07d802307fa100c01485010dbe1b5c4b4815f12de261c0e184010806090caaf838b10d655444268981065e330417c897326be0bec4b8402984a6147c01183fd080603fc36b850102be0c3c51d80ff0046100c1fe850102be0c3c2ab81bd0f8e201c46286d7047a079c014801b25a2297c2608939097603a4525870d14990c3e2ab823d0f46203207fc1e700461b7c07f87a30dae55ec1ec40ff8dbe1b5c12980fb00460ff420084030a02057c07f8cc12872151c1878e7903721cac2b0935f13da283c4fe82fb03161bcc4ce83b10702550c42f40ff847a094c52d94bb0eaa033432180ff14850c3e0af840108063304a1c85471cf206e4395935f0f8e2014405885b122e1d3c4f68a0f288627f2129c1e701f6008c1fe8401080625fc280815f02fe278c11e82530dae29542b087a3101a293c6608a091cf221849af82fb13ed094e0f3897f01f608f4201802307fa14040bf815f0b5a166c52986e90f5228b452781bd1051079e07d802307fa100c6d340fb804614cc07d8a610dae2ab44b2895f0aaa1e8c0e1824328761f3a07dc52112c5008e187802280d7088c0d84023a6c2008c07d80ff0b3616a433180fb00461a8c07f402381f601ac17c802d004600a400d85210a3e29244ab8a3126be27d437986d70aa20ff41ff8a4b0f46079c523861908ce12ec2608081147e24d407c82411bf9079e52587a305f24d7c4fa83e30aa215e40f38a430e5a234448789b30e95079e2a8840108063304a518a0281ff0ff41ff840303ce03fc129849507e640320f3c3ff0806079c427848f205e141480f43f38a0a4022129c3fd07fe100420184d281ff126c24680fe83cf0ff41ff840323a214148e240ff87fe100420190170a0a408207dc5a31b3a03ec01680230052006c4ab40fb80d6168c34583ff2ad21e4420084030a2e08ac25c82230f12153c0f383e3030e36746c6855104a60fcc1fe840112c6257c4ac87a9047a06f423583dd102a230c45d87cd0a6203ec07f8147115a52aa345c3ff2ad21e4420084030a2e08ac25c82230f12153c0f383e30dd636746c685511276258c4af89590f5215ac23589650e5a4fa443788d30ce2250c3458243070e0fba2d1c5510ede29542d18a530f3e28d4397897f0ace293c39681c3132a090c1c88a968e5f29543cf85510802100c11e87531982282452081bb0e5e246c49b84c127ae191c52847538aa21d4a2d1c06b0ede1b7c0e182f913c6168c5278a550a6655449af837f13ed1d4e3a98a4e909f0ffc200840323de14148f047538f522954396874f122e232c1ee44d3a38e14148df44098aa24d1a0f3c3ff0806367428e894680d701ac19181e71b1a1dbc2d6859b0dd1079e03583230b5a166c0f38709129d079e03583230aa200b400d8401080610241be84d302be081c0c281c30ea60e644c2938b10de202c9aa81e7141a330452c4753840e070c0af837d0aa21d4c4bf823b2c4a1004201935503ce28246608a4e8ea7070c2a8840108061d4ca1b897104760fb4437880b26aa079c4f88cc113f11d4e42781c283cf08ec0de81e689a710241be806b064616b42cd876f0dd2134c3a988550386168c52788ab13f1215603584090ede0c8c2d6859b0dd2134c3a9837d03862154aa88a551157213ca1b4855aaa227f2427c84f10ce4e2a3e7c72d0f4a1d3a3a9c37d06464d7c0e185a312be55444b245a38802100c660856707a9134e19185ad0b361dbc374837d0aa200b42008403063a0c7c1cc8cc10386168c10084d28b4725942d1872d12bd168e3d2874f1276246443892648a6716b42cd85a90b46256a204c06b0812141e191876f07b5102603583230b5a166c2d485a3040e08042b3856b0dd2134c2048a5512b6293c45c89f703860dfcaa844d38b5a00b4011859b005216a42d1801b063a22e44af896512ae070c49f872d04864f62204c3ff08061024269832b22ca14148b444d387fe100c8618505217d10261ff840320ce1414832435983861ec441841c181a638e2035c5ad005a166c3b784fd10aa1ba41ac831d063e0ed40358399128901ae4f68403080233044f2872d075236344f189270aa20fcc1ff81c10a0a141c26984090a663f0482390e3216200fc05992770c5a53644a287530fee06cc13c891724761eec040827300d603f415945339b1a278c282802300360ffc2df85331f5a251499e81b3117210f412480a48a67251445c8249048a24b44b780d501a622aa204c3fd07fe100480490d5228246fc83f803d058a059ca1892f88383100c2008cc113ca0ff40e09145201a436416289a0838327b439686fb0aa21004201898d13ba58744f393030f9e245c7e290ed2092219401f84090a6621fc0e08df68f9f2774b0e859b0b52) (ReplayFast.packedGroup 6 0xa62ac866d00510eb611e83ac8c17157445946098bca23d22c0c60b0b0218224abc035011d25462f396108ca30e2c99c401b80361942393c01b0e4d054600d8150929f006cb2f454d8036153245bc01b116d253600d96528e7b006c39e494b803654e24a4c01b2c91074600d81d082e7006c0b949478036504a4a2c01b2c4505d600d817490c7006c431416f803605ba4a1c01b1465250600d8be0927f006ca4d493d8036522249dc01b291524e600d948c916b006c45a49378036515249ac01b254124ce00d930a925f006c9b4492d80364d32495c01b25b124a600d92ba90a3006c910419980360662017c01b005d16c600d85b08f7b51b412f85af9b5e19a22d2c01b24ae18f4b2f43fd892a126c88f427584b6095c42889f28043006416982ed07fa23bc010838513510086477827500320b4c17789a9004225ac11d83ed10ce20ec3de43fd91de096c12b89a307fa23bc494459d8b3a16949164275925609d22d5d25307a915ee83d8295208509d600c827511de096c12b89a307fb0ff49a5893c87fb23bc00c82d306fa16bc1cc82ef05da26a44de80210f560f444b5920907fa08ec43789b9119616ac2ab857a925723bc00c82751253268c49e825b04ae0e5c9a54927858e0b2c7e7490f9f6e243c85549238b76487248ccfb7121f0b2484d48ef91de00641698ace8f3344241628fdc8b5f006416982ed00320b4c2d7802105dd16be00d801905a60bbc2d7825b0b3a095c1ce83a707a20f6c37d879906f608bc72148ef80320b4c176813100320b4c177825504ae09644778f3b0d4639a2477c01905a652ca469c28f1c6a0a6470c48bb8c3222b637c953c87b33f4c14a9004844f089c4a842fd87220f6207dc6f101f506260c482fc85b70b6c7a644ad8a3e12b2345c1cf0d15188e022862291571ec4ada42b18b720ac2432c18f2c7921863d895d890bf02f4a27482988a623ba333c01b05a600649b1411b8482046a16dc29d2bb5040615095f0804304c4080802104aa095c12c86670d4e04dc8e04101936200844e0855d268e26a2010c01904b6095c010880d097e218415589a9136a19c408082db04ea268c0a4885f136d16ae12d8257029226dc2d7859d0b56169449f85211051218640684bf04b60f3400c825713fe2814121867102020b6c13a89ef0292281cab88521129209e4505485f848616bc2ce85ab0b4a1304ab8851f135910662dd864e8043006416982ed003212fc01089a913d626d2010c4bf079e217c00c825504ae096412f909b04ea12fc12d802104aa095c2d2825910c227cc50e81490876288485884190982284a430c019261a0b3c433883b189a28f242fc01913b227ac4f04855a2f600447f84851a696253216dd30d25820b6a414c279137d203600c82d305d91f1e0e6856719851ef675e84bf13691d5616982ee804f0b4c3de401990a21d5400c8107060a19ac098813705d6009c4dd89a90f5a090c986934719c621b446d86930be6203424e89b0804f214400c875504ae04dc17582550b3a16ac2d28027144e2864331864b1cd24ad47ac40278eaa00640838305026204dc175859d004e55d441440278eaa0064986886d11b64d1c3d88851020e0c143358131026e0bac3e388550d26009c2d58485148a154c2af855d14ae260ca838a5c90ab09542ce825704b217cc14d82a11e7655d485548518eaa006408383050cd60bac4cb89891316090c671864b1321081eafe8cfc82330a5c85240e78326024a00cc2f710a2262c42a802104aa095c12c80190d4e1a8c4d480e7014239a4a998f3a81cf046412b82590eaa19e4174822b043a26a435186a7131609540138019040e39a40d780e71e75081e3aa89a90d46262c3e38a1d0482008412a80270b56006404080a508c24b743f78485143254cc46480d71142248c12f857d13b21ea41cd8a2a8233095c12c87550cf20ba4115821d13521a8c35387c7143a03e44c5802104aa009c2d580191e7242a405280a108c206c42428a192a66057c06b81591246081c08c897490ab24bc428c2f7261a21bc3f893470f62090c3aa825704b219e435186a705d203cca99885f0242214442a485f8eaa15443e38021004e16ac00c89291256214441480a508c212140ac893290ab26249d9899090a3020412a825704b2374c734849d1e7626c20c0c18107a1213e07c8cb6909b44748de829521a5212e88b8295236920a612a8259061d205611f95a0901b095412b880b9ba6578c78d48059fa63ef41498f208f8f044c34183048eab27244e6825704861d4c986896d10d655c49a388530aba154c4eb89d3079e0f3490f89c3138e27443e385212b121d523e7c555268d1f362ce85ab28a11f1e4e48257071a0dfc3aac94113aa09e44e247538abe4d1a3a6c7a10c921d321fec1d707f91d2e33e82e88e5f1eac65b470d809258021ecc5fb07b11a2e18b83c687b3090c33683d88b5b0a6c15090a48b530b7417745a39636192458f459ba79a15e641f93dc8a9f19e44d345478bb216e414a86068a3b010c28e45338dee17c2298c04302861476590840c89a724746624475809a0292201c7a52a8e4822200c7b1196d0ffe2b0891c87fb096c12c8745078d0fce11e855f01aa046a1f1c11302120bb21ecc7af276d0d6e86691b7058e44e21acd00508823ff2197d5c31ef50c3e78f952c84a7))) (q (ReplayFast.packedGroup 6 0x170c6ff8dfb09f21ba46f889f7008a16fc17c857308ba37044f1843d110d2806117822113ef06bc4ee49edac4e09f2443d3990ef5098e4438263064f0c8c928426388c60df43c9888708e60c9c0f28323029a00043c2872909f21dbc96a833d1b0e3a441318910910f27f44f689fd029a00042778a01110e280c2c6832b0ae215cc4fb93651bf614146fa4a038ae60a6414b829103ca38ac6bd850508ba388a500c88707160df41178571044227f40d88b3c8b1b38ac282858c93ff13f46ee4887910e053400084ef06fa08bc2b882210ae627f40d889f726ca28046ff8dfb13fe37d2500c88713fa0534000837d044208bc0d884ef0ae20cac7178e2b0b1a27fe2828ae893ef37841958e0e910f0df4191814d000208bc3c9827306f227f4277888706560c9413e8dff1bf637a435e831d09f2007c6f889f70b7e01146fa843f1e2e276a443c37d0f2608bc139837913fa0534000876f09de0c8c7178e2b1bba0c9c70b86bd063a007c27c8e1f13fe170c4fb88471c461c2444349ff93fa0df43c9822f1c5e08840d887850ae21ca49554887887e276c44391e293fb053427e800084e30c7400b827093f75394a4949f99c5653646ee49f78ae215cc2f1843a93eb04dc97649f38a0a276ca8494aa93e32d342aa8b5293df2b8c1c58b3693db38bc1958dfe93cf3a441948df0830b01240c249e58bca18720eac5710ae607524f1cdf506523a524f0cd830ae215cc7698ec908a255146c74251808609424efcf0513b63bba4eec725067d276e282929093b331cc2aa8c7693af3b3472e8e6e93ab148c2908d3c93a715c42b985e308b210ca4e8c5710ade3aa4aab8f04939b16dc0219278939739dc77249bb84e645ac14d8d7a930f01049fb441d9d32141474a414d829a10721a6d59f178105364c3814d0ade1acc1a68987029a0f3c36b8c1516710d364c3834d079e05342b786b2869b261c0a685710ade0d3475b86d70d650d360a6834d26f2331a1a6c9cd029a15bc1a68551137a272c4dd49cd939a05349bc86d71a3927364e68571029a261c55393791849273e55c8555156927362a8814d130e27342b783cf0d65273638489cb074e386c57d825f1625272e110822924a209a46db820a939308bc11087250361261e4c3841c938f04ac4e0c0471d9602924c3c5510452330c0bc8986937f34642aa8d1e930f15441178571044215bc2b981af025a539c4c384c4937b31142aa8c408b270074052441d8b261072475c3911709164e0a6856f0b25239628f93788b27076c47285930aae34642b795b70a421b5c6a846b38d662d6220ec14d11ca10744758bc09377097c71748ebab6e148436b8bda91cb05342b788dd91ba2f742aa8bd691bb155c2b08d528d63336c66f446f9d3a0ca4717434d99461554654414d88de26ec475834d08be05342b984c288df05342b984c309161244249846f1dba1ac46e1446f88be0d364dd88e50926237478688dd13762394249814d069a15cc26184530d62371a1a6c8dd13762394249814d0ae60d3426184610d6235ca1a6c8dd1376239424981e5029a118c1a680350536093c224806107f215cc2648117011a1f4c4408ea308de1eec358955891bb23744ddc56f0ae6552c4dd848091cb2394475c9c11d9a3bec24c86b11b9123960a68573098623742a8822f044208a42b784610d62372406e81e102be06bc105855315a123760a685731d0e26f20a6c56f0ae61a144df8481029a1a9c0f286a3137a3bec09889c10b6a131421e845308c23bd47708d9711ba0a84a878e2691bb01840f2830b0c0a237447288810fb635a44ab89c71de11e5e02f8061015505360a685730ade26fc24086a311d626f20a6c6a30ae615bc4df84810d4e07942458491137a3b742308dab029a0a84a878e3a829b12442b9856f137e12042458edd08a63bbc2308dab137a130440686a70d0a1e6c3cb878d0f0a1e4c0a6895b0be105360f2814d1c76174c97786d30b610536185843d029a1aac20885b0938f13d413e414d87f209342dc8605029a23724e2cee508a63b4a4dfc6a3137d270e0098eca937f1e5c3c689bb0c8226f44df89c11df6122c76e49c1892e124476649bf80a6165c92a84c1250d26f64de8dd909263bea4dec49d092237224ddc59f0ade15cc6b192c50906007496b89bb0aa2088411484ff041626f47888e0b1e0a3764777850503c210724dec55104520884105849d1b8e37446e685050b2526ee4dd8edd093a370a4ddc497093237624dcc37906f60e5c18f49b781f24fea4dac29f053a54724d9c55325a126c633f867b1341234e59788d2935b0d14b2c49ab808e50924d4c09f134f05fcb2749a38aba24724d0c6dd0d9a16c24cecb630a422d82088c10d022224da37ec6fd032a145a1d9c5c30e4a211a16cc2d90ef20eca4cac0d328b126462ae9346931b0914661817900d5261e23086ba930b00844c8480789c2145a0f4c80703d1260e0108988930310fc80e497f90a206ba03bc07b00ed25d630b86110b6125ce3d68cee92e30354959496f81a652824b6c947041525a607c823f01ae4ecc2358965823e1dd4a0187e892c74ef4978495f8cda192c671495b84e64c8c2f2846292b3044401748f5872e5082459c0e301ca214237ec5151ada1bf418e47fb817e014c07585cb0c6612fc331455984521fea1dfc3bf07a9) (q (ReplayFast.packedGroup 6 0x6b40f28e1f006a057c0ea80071c5627e40a1937308de1fdc2c2858d114d06b6003814d0002387c2db844f26e613bc715408f811e06b41618d9f0dda38bc2b982650b1218146d881e48c0b16fc003857306160a84729881b0f8238942644589800e15cc76989c508be079426482a11ca616e434284dd90361f04a824265835a367c3768e2f000e045c1328ed3138a117c08081e484cb06b426082c31b3e1bb4717803702623744132882110fa51ea132c007029a000493f92831e2106b61618d9f0dda38bc2b981ad000e15cc18587970542394c2dc82651036045c3e088d50c090b0e6cf85710ae610f4114954103c9023e04784dd058508a621e82288587053400084f91b1e162421f82c28b131bb46bd8007096a0d1430387250b11181e37681e51376118a188c6b50621137604784dd068a1626003814d000208bc2b882210cd236bc27e81ae8a6306f441845258b32186a26ec72503aa1bb40a6800109de079400384dd09f2387c71588870b6e4dca119c5210cd108a62b98e4483ab15cc21e8451035b39140f2408f846608bc3c28571044208a43c98d8b0a4a057c0d6808f087a3aec8fc84470e520754759408f844208bc292815f035a362c3768e1b029a000411985710452023c75d84ef09ba2d2c75c81d52ad5023e2928d8b0dda386c01b80070a623abc04787d90ffa1624a6c8eb88b1305342768000811f00dc04793111b8a0a8422f81e48a63001c0a680010b7e4dcc2778eb88a4b27f46f64507806e0a4c6f244dd800e079423185251ca511be00380a70fa61f6444087fd13b653644e98df4883b1c241d343b39d2254c472542c3887a13440f281d51b2611347644007800e0c8c0a6800109de1dbc26e82c3083a0c9c23783b303ca118c2838e2b1c5e387c02185b7081a21d443f88810fba276c711877d137635ec3cb89568a0f14bc003446f88de0b0c003852f1c2d10760a6800109f210f4161814d00021dbc27e800708de0c8c11785710442107426881e50e4a0ecc8fc8e17069206ba268c43d0896278220ec2c3029a00043b7800708de0c8c74e8e2f1da60ecc1a4850703c90b0e20e81e509a20c9c161843d13c2112c283c44f1b3d0b0e268841d08c6079428384dd008209340a6800109de11bc2b785730a62552416185891b1e3b44766879707f6050c059952b011d162620e850708de053400084dd03ca118c2688531052a16e418580410ede0c8c20688770f82151c30287090d0a1f444514531852a16e42c485311ae63744a6392cb011d14c614a85b90b1e27446d58ee9196214c406a94908b1f0b2c24d95ba8b13363c6e18edd1c9e1496486808e89a3107423181e5052a141c0a6800109de14942c483271b863b44769858f0b2a17245d98edd1d92393c26889da8b1f149423783271d22141c6e1814d000210740f2858908c60a542dc830b09ba01043b78323108e1c2430388e71046483c72782c51dba53b47374589829a000421e84f913c1149620e81e5080a149421e8d830896272a292c41d08c6079414a8507029a00043b7846f0646149474e8dd10cb20b146af8e7c8a4b107423181e5052a16e4185850709ba01040a680010ede13bc191840d0cb221d443f88771102208c3e085470c0a1c243428525239e211c2ca8bb313be0b2c6e689db1b8d149620e846303ca0a54283846f1b76393c1628ea90d5a399a20ec4dd00820534000876f09fa001c277846f064615cc39285c3076613e43748e991d3a279c29286ab0b7e162422e8dc1083a10f46cc4589829a000400384fd1401141e0a680010412141a26ec14d00021dbc27e800708de0c8c13e83b31bd10c9e0a684f900010ace27e8d7684e3053400084f91da5023e01b805f0526023a131c14d09de0002003c26308de3a2c191814d000208bc2b887930ade15cc35e800703ca118c139837906360c74012801f04e2386c3b783b5052a39ac15985950b2e173c2e4843b09123abc7628eb31d6a123416384412b750ace3c287930e52211a138c26308de3a2c35e83230f2608bc003846304e60de4138400784c611bc7458323029a00042e180070ede211a003c2630ade15c42378e8b2aae3ae44fe8ded045208cc11782211d7606c40a18323029a00043cd878d0f0a15cc27c86d71d5e010c1938e1b13da11747598505087e51ec43a923b110222a44ed84dd1c8e163c2c4895b084a4f6c00382d305664c1c23294b485670ea41da82b31cd527b62df814d000215bc6c5844d0a62076c2b64887829a000427e827c88df221c19482f904c60c8c119822f044208a43c9846f06ee386c2e889ed03ca3aec4f98e47273e004c91349f384c60c8c9968d8b029a00042778eb913a63acc22389f293db098c0a6800109de3ae41948e1b046608bc1108229001627b475989f71d7527b613194df1b7e00ec2e8800b0be6098c0a680010ede057c1918233045e1e142b8822104521e4c2b981b11d761ca437484f923f21684757843d176610ec2db840d1b16017443f829b2a2511be443832905f2053400089ed03ca14bc277846308de38ac4fb8a031af626ec02f845112ae1f7443f891109f2387a501c77d1c4527de22289f293db0c8c0a680010ede1c942e186e913da11946e049ed82be28024f1ca6f0a4229ca443c26306460534000822f044227f46f6827d13da3774277876f0e4a) (ReplayFast.packedGroup 6 0x8ac0ae48458dbe2112486c063129d242e42892688f730f9c1e583bd0f720cf2442c8850cd123760e8854a917b1d7c19e4229845219a20f6c62703d922c606380c3086d22a6193831c84f34f7413c85e10c3d12262a28488906320c4454901f058a453a454c2c705963f8a453c69b0bbd122631d8488910f1c9443bc345073d0a9e15383ee8453148c1144847824e046a418cfc121d60b248584803a16e3f2416491008fb332bc64d852119291f5e2b0855517991eee0e981cf005d1dee027819f034a13443bd80e903de09f23cec0c7090d1e6e1f4819102351e5e123830a8f270924083811a8f1b11ec3a0964d09711e161cb95b08efb14845b3477b901a134402788b501d11d760c981b08e3f199c174427185ba04fa03cc07900ea046a04bc06f012e01b413847198d4e49aa1e0c3c1023507762df81dc8dd307bc08d4529891614a203bcc17180e19a41c38c088003000403b46c1800226aa35fc00112a11ae6000962a8b0700042c1460780021f5a302c00111611696000875c8037000400d458d800231822c4c0011ac915ce000965c8ae3000438c456f80022afa0bac00102e91346000958c896b000435c44738002584a237c0012751118e00095fe88bb0004b194437800249821d9c00115ad0cf60008d6a866b0004721432780021b02185c00128c50b0e000893482ab00040aa42b3800233fa13ec001265509c6000923884cb000448542638002395a11ac0010e3d08be000892a8443000492b420580024a720f2c00124c50756000924e829700040a5414d80021e7208dc0010469037600086bf269102ae3b688bc811f000403b843680c7000431c85a480472f9c46e400b807a00ec82140078b6e1032000c001087a09c2000c00b0046023c003827108ca07942db82631dfe4dcc047814d000237fc06e8dd1025a0812005c063029a000401180ab087e002c28284ef023627f46fd411b811e11940af811b035b1a9ca32411b8dbe27241324063804602ac21f800b0a0a018c0f2814d000213bc23181ad1c55018e0f280ab00161414011808f029a0004239806310ee1f042778463069238fc75c40ab8046023c08d81e5089616dc05581d5035a388c2398043081a21dc3e08e3f06923aca0eac77d011d06b60118007052a12d208dc573011e1194401400b804610fc0d6811b0ae20754110822f03ca09f495582b31c4e0a5400542b383ca0acc239427d8ae615bc1108483003a0054aae808e845f15c40ea8221058647e2110c1d5004610fc0d6811b011e09f42328023087e06b408d81d504fa0884117830b03620df40a68571123a3432185c023087e001c2b882c302fe334a13ec08f03ca0acc13e80dd03520c9c388830a864f3ad472f8dbe8617001cab642b3804616dc185843f000e018c99e8eb110e90756011843f011e001c3c285710f26075439484650dbe334a0eac0070ae21b7c665837d03a906b600385710ae6338469b86df0ae215cc047814d1ab606b43d4809f1576311c120857d119e34844388c5e8237008c21f8571094e046c1598eb7004610fc193808f010208bc2b882211a5e027c559817f03620df42008d16864f001c2b88cd88567008c21f84a70236001c2b886df19b1046e01185710ade123c2358d39023635842b8856f000e1b7c672411b8ae215bc0478081029a1ea408d8b67013e2af2138cbe3011d09960038b108453148466941d5829a24720d6c5710ae62672011c02303aa0534000822f044213f40d8402383aa053400084ef064e3b440478007069206a470f8df102860104a4987fd103e0994193808f1da607540d48df10692387c003814d000213bc768814329261fdc4548041049a06b46e18e5f1d9a0fec2b8857308ba3b24282877b09b63a4419a8ce10452008a0eac327011e15c476981d523f21194193808f04e20d2470f814d000213f46f884ef1da2050c00381e508c616e414a94bc83ab0c9c0a6800104e213f46f8872503a909c613883271d5e15c415991f905860794231829925550b0e232808e85671b7c193814d000213bc768808f000e1e142b887930ae6377c33482c30e5106b60a6800109de0c9c768808f000e15c42b984fd04e237c40d682b303aa1b7c161c45d1d92141458b42b384e2023c1598571035a11948fc42b38ae209c40d691f9087a0c9c0a6800109fa37c4003822f0f260794231830b04e60acc75783790e2219a44c38b2d0dca387c1ab833d1d210ace0f2830b08c606b40a68001064e13f46f88271011e001c2b883491c3e261c1a28dae835b053400084ef064e3b4427e8df1028600ec0d683fb011e001c11782210362059c1a487f70ffa387c454881f049a1eec114826583ca118c14a88c084530174138814d000213bc1938ed1011e15cc22e8ec90ef601a41d941d5864e3b4c0f284d10616118c04780070f0a1e4c3848729130e0d2470f41ad816602c44eb408f829a00040ea808f09f2363a047c1ad008a07540478007029a00042778d9b28f621fc40094d90565023e21e81d5011e0df411787850ae208843c981b51b3e47e4114872883ab07540a68001058613e404781ad053a001c25a8ed303ab053400084ef011e06b414e8037000e07544fe84f9096a001c76882651be21f643fe94d884cb029c6e28da0835b1bb40a6800113fe053400084ef0dda35ec0478e2f064e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee41859563029233c215ec2ad04521edc175869d14961172156c131117a507c11484c1097e045c45e82ad05d604dc3538139057a0c3c15f8abf073a248c47791c12ac60a241438baf0b3e004c00e84df090a25fc27e8158924730bc61189a30dae30ea15fca4f1816308c1bf8c18857b1a9c3db82bd073a0c3c4f4844d00ca13e427f960f10890af618789e90e52111c37b86f9086620c2156c8bd0452130425f8117026e1a9c175869d02720af43db82a9057e0ab41ce8a4b249628041f38e611aae2aec52e8e691b4a056c6bc90a11142248a15fcc23186227ac60242bd917a04dc35381390d3a04a417582290f6e130425f82bf07ce2ccc15e839c857f2aec52e8ad0857b280431e82bf057a00540e9811b115e33c43f98ad096671ca437b86f908662b4452e84ff09f21b5c49a83da949f0a8c14e9161149b3f2c16490b8936b56dc61648bd8dbe08a221ac433086a1654749458d946a094c16489f680ab01540bf922a84531bb411443c584d648ac2cb801509090f0624094d709050b5e89c91b705924002114c1370262045c25f84c105d604a4353869d0d5204e416b83c1078a16343cd839703220c3c4f492fb136a558c1b38d6d186608a412f92f1117a13ec40183d125320cd469f48bd8f7e22f403249b5a382156461948bd93d2113401c883100c22d9a2c6c9e92b264574ab191c0878b0f142c644df80ca1efc187883115a2137a2c6c9e9041a47e21e0c3c10b1a0fa452583bb149d16361f482bd0b1a18f452643c187820f1697b879a8783492c1e288bd14ba2ccc1e091f916564ec44da8bcc87830fa41e04bcd96562d8656e8ae1071a2bba599c3232a5e47e42198b2b27622ccc3268b61136b26d45d9d0fb05463d125b0c3cb15e12cce7cc920521fa04048f243c5a4960fa41e28b330783066c1e09274966747e444d93b116550f169258abb057a0aecac9859f003a4ae479c889b15c90b5e09c86a7026e0bac09884c1097e045c1e282d7074a0e7c5b0817f175e47045994baf85124f441434b6180ca0c3c01c87bf074a0e7c5b091c12ac60a1c568805d16cf4adc0454b6186862ccea4b8c3313d12cb6adb8c2485af04dc0988abf182e2cb403bc0770cd20e4416b4b2f983e30b41c38c5a965b2afcaf78906957f44fc55f82c921592afe7de82c71fbd0f1609c86a90d4e04dc175813109822afc1cf82ad00ee2cb41e28c3316552cb603b839f22ba2cae8db893121992afe09c86a90d4e04dc1758131098212fc55f48d3984630bc99c8b82878b04e409b92bc855b3ce44698acf055a0f145234abf868a2afa52ec2bd0576165c52e48bd8b2a167c45e4ad79a6a2f242b093471a112afe56b8a4b24962afc5678b2b165a015c0d94b2d8dce1052595cad116552b3e79c88d3159d2b5e5258abb07ce1afc56b4b2b96d62c86a8f8c2e95af2aec1dd808e95a33d044fb82cb14692afe5258907157e3ce4b0b8acf92b60a2255fd24b22ba2b94a8f8abf002a0aec1e58af10c9a46da55fc13308292af6141802e95770af415d859f2b012ae62af8bae956b066c18541bf96be2ccc0df8b2695674de46844aad8a462d0a54dc22b043a06c254bc21d0456043c0da81b100920292541c0c527f90dee15b83b5142e0dea45ed58308291d0e32085b08cbf22f432f473f8e861cfc4ba4a7b8b82198a45ec8bd263929be19e92b494c31da43454a25878e1cfc5124a5f817e12e20b7c17b02dd297600a841494b7122c8fa4a5987ce0534518c205146129563c48a5494af181c3304a4b8c7a292a52ac641142d294e3a294a6941707fc50546c1808e517c3604a518bb2175c88946738ce6253a527c11b149b0da40a64a4b877a0af2210d3650842497a524c0010871291e03c8286948b091c10547698f120ee41bd47618ec21da23afc7b5148a1d7c1314a458cf20b4c00c83eb0cb61ed432e875f1487285c0a643778f120ee41bb4a35946a3d5422795b894830de41bd8331074d28168698a0520f928fe3d9845c93bf48ac135801313bd28f61cb8bb49477256c1464a35a012404c2248f2294670d9c0a646fda52a1bf2518c73f0b6128be6d187010b6126064c09009088a404a4c0c44b130128b651690d5088a437a516c44b087e43a2515d5a91e5128a60289286944f12ec9b24a258e8616c2510c2c11407167c5014a1fa0621c4481b47698ed2053250ed59b211d286e7d58fb5091a3eba50cca19210a3cdc22190889433286422784411e692866799844920fd285e38186ff0b61284e169801907d60ad41dd88510235283e16980190d02283633e894e9417539c075819d09a1282631d814c940f0d141ed4a05865245b2501c5a70e0d280638e8723029927fe87d90db088243924fec451088a3c924fcc3bb07a118d61dd80c50c6927de8f593d31f0a11047c54253a28e27dc1298f5e93ef11042218f6293e711048d449ed81b2035c53d49e781a62efa4f0d0332b0a403a4efc5950519276e2f68dee8ff71fec710451d985614846134009a98e147443f80090fba255a4ebc32b2979274e12288ae93a3172ca71422f928a08ba4e5c05301d527262db9228938b06ac0d184d0937706ac4d5c1a30235261e26880ea825f251c08d4125825e049408d495192a23f342da8fca92a316e42de903a86134c241844935848e072c105492b962e147c588415d844a) (ReplayFast.packedGroup 6 0x28222a0c5410a010c26314830893df27bc5884b6197ae2d82673ca3f0739339622e8a3a99c318f431c8a0099bf11741ce4cdda42e3fea66cccd9234210fc8d34cd9888a112c8cb4cb7808a32da669cfd10022443a1fec3fd1fa9332e2af8bd0998332e453d4b35895e2cd49244a4387d2290a3a0d58f090a120c3a08a0088c7118c53d4cbf8e064f6a40bcaed102e2dd265cc59f0b2e18725f3c03f17cd32de01e80411f5532c69bc8af68b434a1465a45258b421492652d5b717012b3e5678ae498bb317457149d1994a2fdc2fd8ca6937338dc3fb440d8b6e1032448c8df246e36d2206c891081900262268008812f007404b47c9832226e22b2c49b0ac905d612281748f1b17ac923467b8cf61e32385c6bd0e151e4e1f587928f0b06443c2465d88c227420cac1950f91196e32e865b012a20342d8412784e6049a2b2c6290ac90bd612082f4995f157c65c48f3859623ca651c3f9266d18be122960e88c718bc2314c8b802a4bf2640cca70a423282107c20f15b11d0e04a880d0e8531f62848d1c98e3030406284368b2700542c94bdf9a5a0e2467d44ab87162d1224fc4ab093d2f1e3d487a31a592ede5db8bc7071a10d46214bc7984a0e3c68e4bb7981a10d46634b57803a4ae24b0c5372aad254e4b0852312a506fe0df8b5c8cb3433432c919c964f12348d64aff82ae046a568d231280e49f2567cb39070a2c9a55acbc707122eda556cf6d09363dea517cfc7092a43ba28cc6e1125906660cc85188e8724b43a149eb955a2cda4d5c9ab1e4e123479749ab8936123c7c941558a02055435d495b968e147c5ab493d993632141c38c7c92771c14a1e492faa7e2c12494c65d0f6a24bc4948da2924746d48d281332b4a1124423d4f11ee904d609a8846916728bc0a6434386862bda3f1c261049201e43c992b88f2f0e3c21a8c8e81cb031c24140e381c6039401745ad87720cc42b744c187b61e5c1e944bf9ada08a21a1c343123912b61be9378886b0e2c1c8866886872c1c2ae8afa85d7571c2d69127052643ea114caf90a3e2bfa06dc7ab241102561148095098204dc09c843501b62fcc5fa95b7068612b206dc4350d4e1aa409c81370982025417582290fc612fc06d81912631036e23980da897f4af43ec44358d4e1aa409b84c1097e0254175822915b21f8c107819703c6036c21a941106164cfc7c044359e72525499f84352b491f8ea9e93050dda1bec56743438a3e2fec0c9841f09ee06c20c0c18107b50a3e1478343052e0a446bc44ad84922b42239cf57191e0e146404343851e36241498e18836f06dc7b6430ba19a46d41508f74841f2c141c88af6832f4fe4582415b853a0a447a94127851e256a04ac15b012a1ed4114898305d6083c12484bf098204dc094869d024e0f441f3873b066a0c2c0c8879b0e0a0d9c0d781d308e6065c49b430b94020e7a093c37d06860e6c1cb8126846708cc638420f812a08a419f8983013653ea0adc095079e056c1d3839f0452260c1f4893b0322091c0d7812903e21e6a0f1d3791909056e04a83cf097e08a44c182eb01360e74260813702624bc41be81a1032612b4674409b8d921d6c36a892d147d02561148983156a02541eb83e701360f6c1cb839b17be0924260837d05d6049ea4b87d901b5026e1248127013627ac4d540dba6f231ec6428c8f17e6083c6314095956a09244598c8b03260254a4b812902ee0c2c1e940958326076c12482291306045c1a4812b024e025404d81a91276248c4b687950646146427684e502b6078c49e803f015a036c3f187e50ffa20840028ea71bb5322e55a8249098208a44c182eb0fb2000c49d84bf026204a464583d3073e06441854c8b86fa0d0c1cb92fb041612b62a884ac92770924093893b135522ce55a84c106fa08a44c182eb07320e6c1e983e70396328c65792f102f222cc6748551097e12b6afa891d191612b463d4caf8252274a651c249024e068c1854ab5956a0cfa64bc93507a52ad655a8a06895b318c2568c88956b091c2608229097e04a434e86a7192e0d1455a4c978f6e260c38e834507a60e74185820506ca33c4299894e98e7159c2414c61818e00ba339c6750ce5317659b839116a1311e888829b1ed930c661d856117052e262a9855f1711309e7bb8c1fa3720a848674ab587a62ad41ce48c19b0a230260cc31d1ae928f61ed83d7062628f2568d2bd18650dde1ed83d706ee2b42114c6a30451305e291851f1a020e146924c159a5e14846994c07808a3ef2602d13d200a0b1486848ef8b6e23ba5f3c0431f412f5e5eb838b071e2d0a5ebcbd70cd12f8e38085f097c34444862829523412f7614c829f213d2f5e1c88b0e87b30f647de4bcd8196251c0e983d6975f0f9c08d4077982e01da5bfcb8b16fe0e1c5c047998f3242aa5b3c59f08752cce1eb83db15a30c4c1e34a5d808a176452e4abb858e0b2c7f64a5d852a2722525d0a31e8527ae04a893b0f760f5a491c3d307b60e9c0d1860491df509c30048bd87b60f5c1988a5282972144017814b03610afe8d18ffb059244d215ecd332b9a30ba156c2cb234508a609882bd0d4e08a415684c1097e04dc094869d02720afc36f941e89bf4de461142bf8f6e117415f86df0df61ca41be875b12460f4c1ed91c106ca0c2a15fc7b708ba1b7c18789e90eb6111c1e983db1062)) (q (ReplayFast.packedGroup 6 0x6560ca828922ba507c0318ae316c2000c09986ad0c4237049c1861f0d4a28b2144c19516c2507c147819500c636148fc895309de0cb479c86212c5a37049c185c30d4a1a6c3ac88b2832b065414483af09be018c2a88607266a2b82303c4df0f9e147c57486f92a7a0bda26fcd9b0e9a24aa1d7c3af0d2a06521d7cd9303290b6e19693cc851327bc0cac195026609ac14486ad0eae0a260ca813304d6018c2a882890c56308a144c3af219906560ca80630aa224745704195832a018ca0f87571af23ce412f82db162d065657180630aa2507c0ca8f39075e0a2216dc4ef06590a2626f8289169e1ecc59b8b53048656849f08e6280c7018c16d85f9832e24bc7ba8d850bf10b6e0318b610c0e0b6c031941f0f0e1ab647f86ac8f0f4574442825f1af1181e031860715c62d441c78b108c0f507c03182db0c0e36145714607a3f24574442825f1e720cb42708b51169a0e3c8678553168d0cb692f8cf90a2a145c2f694b885b729a4031c06315f2018c6cb941f05b60cb426f830b15c514a616982ec89bf1edc5718b111e72097c144432d85b6018c6cb941f065a0c2c26f432d80c62b8c031832d075f097c588432d85b6507c79c80631b2e2d3c14487b3166e2d4c17dd38b27c20eba144cb110f0e4c143c18729096a117467281270df22c941448cf9003e2d2c16e90c72b32141485d90cb05f613ac5298b3085b7018c0cac6a7283e2b8c6c68b4f0c921b5c5a940639b2e1c24a0f82db00c60cb411488ad03290cb609991b31eea43348da81df089e00dc709832d022e467441091a5105249543f291ab200202cc24980de832b507c57986d715b23ce417685a905a62c0c2fe8f79227a11342238af72342469c58392a92aa220a444891ae80c70b6c6cb941f0e421c6c4498685012a183440681df1e7a3dd47bb8d8904522bcc4a781950c4a081430380630c6e4c1c7bd8f5b1ee23d9c2de84910652194c79888e909fe13dc9208f6d0a523dca449c5c305b6365ca0f861d0bca178c56c95cf0452598427981b7089a10fc7b742db9b2e507c3ab8783260a224c04a87b72a7a117437c88ff1af251d412f82db2c6233e47bc84451edd23fe0998f75219a46d422786a3233a46dc92a89309127365c3ab941f0d5a35e4449825f11fd1ab60998f75219a46d4227919d24aa400416582c5236e1ab489c48939b2e1d5c36d86d71af2507c5b48451089a468492a8c05200a224c16591bc96d33ddc7bc844b088a3db47b7882924aa3dc4790849315c91d5ea0f875718ea1a9ca0f8b6904be35dc79e47578e361c842e18003219a229c1108d9d236e1a843ab4d9d85960b1c800885f227131d635385c30c3a36742f9872b18e9367638d87210ae60bb26cbc6951b2e27bc6cdd41f1b1e1d346cd81df1e8a0a7c3538f969b37363c3db8d9b1e721e0c982812708ba33e41448f8105ba1a8c2e7925513d1366e3538d8e9b2f1a543a68d971257366c17b892b2a79366e1c0838b05ee2c8c6ccc6fb2a792c5e28f8b1696d3507c5b48d8c9b2f1a546c9c3e10e9b507c04a8d8f0e9a27ba6c7cd9302b60a7414f8d8f1f2d364e7a282a3052e43ec8528d8f8b8627923a6ccef012a1d3447fcb6916362c3c36b9561163e23fc43883f09b1b0a3c2e187210e36177c30e814d0bca1d5c7ac4b698dae168a3a6d41f07020e2c3a68783260a2c8c51f851f07160e0459182ed167a041c0cd84c08e9b097c04a828f0be6170c2ef861d0442178c395940d0a3e1b5c279966116d21d345b64d8b8c921a3a34ac6951b0f56dc5704c7595da1d3436b8af08e9b19243a692e10d1d1a563e789ef1b0e4c146778a630a3e2ba436b86f915e254f45768c750d2a2b0c2aa8d3b15d5361e5318ad90dae2bc428f8ae90e36170c353861d15da178c34a946925cd1f3e4f78ad9012a361c9828aed0a3e2ba436b8af129a22b0c5708d3b0f9e2baa6c3c09515ba170c30e85e315c2147c1bf8ae91ada2b7a6c2c13304d60c2c9a795ce9b073cf46bb8d789af704cc135830a9af335e4228844d21a24cfc8d04d799e7a3de499f844b1ed917e60ef8c0117ea02542fc8621236935de353844d088e431486385c51ae7178c30e4d6fab6e302208cc1191e8924ae37c892a9ad71edc17b4d6595fe0c7a677caf319de2b626b1c6a705ed35860a08143230d0bbe1f582ed85de0bb26afc33f026e02a417b86a90d3a0bb422d880d13ea1c7436f839d0a66026c1e98205129d356e8c69091065243e23bec77d0871354e2aa8b6e9aa3344c2aa8d0e9a7f10bc35d4c61878e1a2c63041d183a2039269ec59f264a1d2a69cc3bd07a534de04a866485df02541774b7186c20edc08d477d8e8e1afa3b3cb3d0a422d0a330c77d16e1080610081f70235197e40785c10cbe1d9c3304d3383fe07d408d4d2f8f222952692c59526dd3486021937695ff054c57f4d01812a33fe372866499fb19d42f847878f2a1e1c3944a2d8eb20cf24ffca2d13fd33ee56f837f15c133660e68cd899bb33844a741c3a42e070c66e848b1ffd33662b38a44924733644914c9997ea326c2fd8c98943b1214a8f4a1b9436287424a849b21011d5e2e486070eae1982299c2850a6528265048b12975f18dc2404ab392b62aca18dd5990d7a055e0ab8153175e0c6a679c637090d33be1c58af697af0e2c1c08b2294130e2c59c46378c6e) (q (ReplayFast.packedGroup 6 0x1d343158cf908ce45743bcc6a3045308a455f474d9e7252548ae846708521a8c3a68907157d1d36572924b120e547a197c00901b60a3c197874d09e60cb23a6c053012a018c79c915d0822272c94380b9012a2034369892d0e370ba4176432f80121a8c197863d935a018a197c63d065a138406d828f19f2119c8ae806306ea1b94277890708ce248c19789f1183d18f606682ef051e036c0048095101a018c79c949522ba119c34e86a908561b9c07684b505da241c2d8863d05d203cc5318ae1283615da31ec2df0c7a05343c68d3286eb0b74176428f8d4e0026031834f00120dd41478f3900c61b942d4866505fa08a2315c2dd18f11786315846686eb0a3c03180db0b86186c2f0934506720dd4483465f8c964ec22fbc5f70cbd1b362db85bb237917de2e1871b0e421b6452b428f8bf217dc031834f051d1ab683e905b05923ea2147c2fd29ea1ab4004806306462afc2d48f59100a0b2c79e9043213a017c14781b70b76126c226884904a10a3e0048805059600841778063051e1b64366874d12ea18e431e82208eb34014790829b1fa51d5e1018e308e9b360c5a7864916a51cfea548d1a8d5b0d4403144a185ee128417645f9869e018a2fbc0091e7216bc2d485f905ed16be3b68664894304a4174442188ce49d467c43af8f720b021d6c13127c50bf609882f6851f117c3104153a37a3dec15090d28013018c06d915d25562bb40048ae502a6192c2af83ad01b225cc336866f118a2b9c17e8ada8013036c577828f15da5724031832315e2192457286650aba5344561818300121c446348f9f21320244a728004801346f47bd91bb20fa17dc27c800923450bf644c8429120611a4250428f81b64aac8ae828f08b235b4483428f80c61b9406d8aef0be62bb43d692ab22ba2bc46c5845911ee35b448295f915bd054e1e78ac281b71b7c031c15301b6018c497828f05fa1a9c6bd42fd80c62b62147c15300c624bca368ad905fa2beca0f8f39065a13841d78b0080c7054c14782fd00c62d846bd4063851e036c0a9806315de1ea404a8a63048212ec2bf8ae50b5e2b9a147c15316c2507c0a980db00c612ec35687a9012a1cfc3538f390eae0904147825f0f7a2c4c58a832d01ae505c27087ef163223242a9857c851f054c06d809500c612ec35686a70e7e3ce43ab86a90d3a1a8c14790d30e9a035c7de842100a613e407590cf017e1244864442188ce43140a28cf926ca143c246842125322ebc864474d954e0cb427084f309de2d6423390cf0aae33e4359874d15991d5e4f18a6714da0cb412f84e114e213bc2a990ce8e7f298c5728ae701ae505c3f7886d27162b82356c09514e62d745b180d7282e1fbc436938b168516be06b8a2285fb1a9c06dd41f02a6036c4978ad9160a2c0c2fd85af02660bf48da45af81b62c0c56c8153160a17ec497946d0b5e3ce419684e116022bec2a984ef237116be0a980db15b224bc03182f70d5a16bc3468afa875f154c1d7468d9eb2117c09881b7093620122d7c5c32689036ea0f815316c2036a167c29d1f2d036e0a982cf0cd2036c58d85fb0d1a46d479c85af065a138458c8b130c96154c8de928323711a3606d81530d1a054c40782cf1636036c03185af05ee137c589864b1eb20cb422f84bd02621384240951e8d1b04cc17ed3452b9d0b3e06d815305fa0b3c1c78b74859f507c17e815301b6097c346959d00c61cfc1678f39065a13bc27084f3219e2dbc2338557085233e4569874d879a1082167c0db04be0bf417b86ad16b62d0416782a90bf11cfe5bb93711e720cb427784e11aa6433a34ac4f706590bf60a98b61283e036c12f80630d2a17ec86882f705fa1ab60a984de85fb434c3258b3905fa12f45aa469582a6018c17b8b4304862d744af84bd16c51a36099826b219918ae25e843a89bf203c53d40db82a62d8406d937915c1036e0a98b6102a64aac57684df15de2b8406d824310de232c572933913662b0c90f8aea8c3f4c143c1872908ba1bdc4a294b9056e1d2a0a9c1530dae2bc4570899115c9181e15b82ec8b470b84ac544df95da2b8417d8af082b72f5c5878385161904660ad811882a7054c57d8af30dae2bdc9548b068957414c1498f3086d719bc6574275897a0bda114ca4f061d054e03181532c3a18643db87890f221e5437a86fb283e3ce436b82ed05ba339400f8c1882a7054c1148783260a507c79c82f705da16a41718275161e0e145868a3f1aea0dac26043f189ee497a13ac1530452507c17b8f39260a1e0c1c5838109be2c8a114c5f304522c6c58787af04861b5c58f85a307e21a34434877915a908a6390871b24a20a3c031861702a60e2c1c0827516821b5c2558a570c923d649a0822889bf28fc17685a907b60f4c6ba8107048e072c1594153a83e0a3c0318153012a587430c87b70f121bec79c8a3b05da0b7430341538dae507c26f93051e720bdc17685a905c613046ba815306d6566226fd41f051e018c01084de8c0f004c00e86a301d62afa2fcc131157d137e17686170d961b5c499822984421cfc1e9419591024a4484e4063832a17e40ca8ad9032a018c114809503be3dd46cd8af88453018c0ca8cef026609ac18589e52b9d018e0ca82290df2018c144c6a72a79018e0ca82290512018a1d7c91d15ed0a26a0f86db09de0cb4b308d731e71) (ReplayFast.packedGroup 6 0x54e21a8d11071e331203fc07f059e046402b80030366054c34a87d882a7000c0d9807f05da04640bc82dd02a604c4114415385da046416e807f01da08a208cc00300fe04640d9407f80ae29a2031c3372791015e00181b300fe015c9c38f3900c60bdcab2886509fe4a6a031c8bb09fe0cba02bc21b04ae0bbc00181b325ee0bb416e806310ca4c643f181910b3e4a6c02b8131097a218c27d817f02f213d4240948f07a1018e10d807f000606cc17b86a300c64cfca65833b0841018e176821b04fe01fc16782f705ba000c0d982c304520d0c2298d6d190205fc27d82330f2e054c15c8062868706cc1f8832e8587485407642b9893a309a13fc07f0436000c67c827f08cd018e0318f2084ff13fc0d9421b800606cc03f811980aa3ce203fc2ef000606cc97b826f00fe0464087c5e5021d077e21a879718d506de1e883db056e1c9a0a7c20d157d01fe03f80030bca4bdc177810f8fc6358a03fc00305da053c0c7810f08b201fa0a7c0030042053c0db861905da0bdc3089319036600840ef414f85da06cc0c893dd26964c640da87910dfe053c17b821d0c2a0ba450b80db056e00bc0bd925c836f117c0db420d82fe01da0dbc00304fe064c115821b036609bc176802105de170c10682f72aee128416184df036e11cc3468c80836f06dc159c35100ed06de7ac8117087a06dc34688050b760b2c84e8d231e7908362e1860f0d4a1a6c106427f80064c646b1420d896a16c406d893683bf063c115894f126e19f406dc2b905d1018e80282a11f79000e03186df041a077c06d8003041e4ebc8da81331eea0b3c13f933f04da4a8c17b82ed06ea467415980152002045c1699139089e11fc25e956f091e50648d542d78d06240c089960a85673dd48da919d089e3262106c0630dbe077c001819728da2b6458182f715f6036c001820f03be083499f8131056617ec58242b3ab46468480285cd0cc6123c31991ae841b0bb406d8003041e018c79c8375065a0b942708139026213cc25e810708ce33e493a82b301ca3404a8f41df80c61b7c10680950d0a036c001820f1eea04cc0ef843d05ae0b3c13f933f25460dd48ce900122721a8c2b291b685af000c56c420d80c61b7c3518003041e036c0cb8afb15b251b425d82d7267e083419694df09c20f04a8f420da67e0834ad1828f188e2ab424d829b22390b5e00180db28da2b6479c832d09e6000ca3680db15b23ce4196819700c61b9c10782ef08ce1084215850f0d8e09941a140db81b6018c17786a10bed09d635082f681b7036c00182750d4e0ebc99f85c50c3a179416b43af84ea1a9c65c86210006260c06d806307c204c409483af136210cc42185c7002a18744a285e50bc612e4250848705821c8494c443395b22bec6c7956e84eb1a9c13a83af8d4e036c2f9800316062bf43d6866d0d2623f446588ab15ed0b5e08c8ad881b7000c03180db0dbe065a06dc45f01b60b5a1bcd347190d0b5e16b8843002a171c95286a70006260c407946d0c3625242f1851528d22bec24384ef02b10b5e06d86a700061884a368ad906f211646b682d686f3000ca3685030d4e188421e8ad9101e018c19183af08b235b41bc939f003a0bdc25e8a1d15f50ebe001946d0a061a9c310843d15b2018c191813108b235b41bc89c3273d0de67ac81b7282a16ec79e909d218e00e478b929085af2c141c48af482330464ae7400381b6000a004d495086633c42f583788007018c0018cff00110a5e06c80d714e90026031834f001109feae58297093e3d4a004c2d70006002403183230cc227a45958375102e0bb4169865f240a3e6489490fd1ca636b413f42d78006137c00186210e364cfc2e3861b10860054952880f0012018c16b863d097a121444d93b085af0ebc16b471b8006188422f800309be000c310843d0012018c191866113d20dd438d811905ee045c3a3874d1f3244a48eb85bf2b891d3616585bd1e5257147ec47479e8a436c87e8fc7214a16ec24d8f868e374334ab7919d2b9e2df2330c1310c7b000c17b44118d061042001c0630dbe000a2fcc6f90871000e031834f00051086210832e852f0a6414b8f96893f0a8c14b912688d712348f84371812a03b2185c53b0e8d000e004846b06ea000c35189e8859f0c2c5d9829f059d000e235837506e21a9c17682e30d460254004800306b6317448380ed1a66066c9e6949d1f010dc635186a708d6018c17682e30cf20dd404a800900060d6c48395b3093e014ca2f811b06e21aa4adb814d01da4ec439583cf14d609049ec8c2d0eca34b224fc095065e066c69980ec88d7002435382eb1b0d104608982e8851f1d6478e82a3052e3f6a004c5f90011083602880950d3a28a407580b90e35002614780db001208349558f3908220dd43bc441180121a8c004809501b608348fc828f25563ce419789cb0d520bb425d869d017e0dd406684111d6e10144f182ef101a18f41428a55029a1cf4330899d0482154c23580f9093d18f6004809501b608348fc828f25563ce419780ed1396007402982ef14150cbe5138466841b0a3c06d8009065e18f43c3820d0d4608a48ae874d15c9083616e820d0c551e1e1478f3901b618f48ae8ae500121d3604a880d0976298c573824101ae03e42098411080a114c4a58aeb0aa611ac24f463d8c7a0cbc00480db051e)))) (q (q (ReplayFast.packedGroup 6 0xba2e3c7810b8d198e1208a988cc30904aa7438987220e2454e465f88561452308c07108e913265c58521170d01d667c890300e907ee40684530c2213220f8c1fb03e209f2051c017014502d66208c3f1836308405a8c0c8c8f0d8c1dc814c86330f9c18c463d8a462d7230fc8010009185e30b8b0a8c3708f42bf46178a422c222f4c2a12b750f0e1b083630786089c08d4287852a3d3a03ad411050e17a403a84b88c2b20ac94a85008c2312e408689588c1f148461f45fb95fe16220fec42f17c507ce0fe81f302350a2e67c828b148517e62ec82128787046c1e18d648bb7176cad045f7883e497c1cf433386660c740c681ae8bbf035408e45dba7561a3a2e6d24509b1172e1cd8d5e8b8f1e243c8879511651706319879c82af055c18e44c582f24c82247c48f093647ea0efc1df098915960fc898686d70dac32945178a2e2dfa298c91d190d034602f85d901a114965c080d51509145e55a8391070a2ef227ac241132913a69a383e089bf0bb434e82e889af1ea496787a90e25133e07b9404898b2fcc600838d17d9127e000811b011e0434017447f942e4f72239c4d1163910ce2198aaa886b278421a8f2d08963c8a21ac44d08a2404a219c9ed09ad056e0ad8a62884348cc93843f18dee17e21f0c9e715410f069bc8c9086771bdc19d4297852e2e140698a88875f02e452f438f8f462d121b8c49b007e36a21b5c88d08150d0e42f82e882e708740b9820a860b4de4616417782ee0bf617e8499093646ea17ed007092e400a167cb9701aa2a320dbc2cf036e125c59342cfa34646ec24591b0858713a4683419590ea065486342b9ab82468a159cb370a3e2cf2137cb6d0a422de2116cdcb2af108a636786e10b61083648e8a84836f467c248919882ef468c8cf849d1ff5056e535839114e5054e0a98c2318160e3461c414f82b633ec6f9410f88e657b2065c64713ed02ae6538bf7071231fa02bc6a305f900b6adf90048013558c0044003800606cc0168179015500b600193ad0196015c3c1800304fe06cc016931905da0c141a883d107b61ecc36a861e805b00b417b406388a23df202bc02d00ae000c17b93190322064c0318c0117fe2fcc5f78bfb070e14849b64063800600b417b9319032206cc9c380630262053a031c2ed000600b417b8249036609fc167405594260f42016c003036605e402a86770196000c0d992f7005a018c982810e80c700b402a8677012a000c13f8057041a0bb4174806318022a045f98bf50a462d92031c00303664e1c02a867702ee015c11693cd19f20cb493a8705147a05fc19a92cc805b025440680cb000606cc176802d2a7a1bdc1a881b6805b000c10682ed05ba05dc02b81b3270e018c9a5802d045230cc1374229800609fc02a82ed05ba064cad681b3012a203415c420d8976015600181b302f2211400181b302f2000c0d9805505da19e4001827f04520ba40bb8057041a558c1168c0117e62fd4117c5232b6d08b64f48abf045e30cc6b68b6a841b0bb41148057045a19e4001827f05d205dc06581b3157e083427f83428453025411484c484df0acc5954229800606cc02a82ed05ba015c00181b300c64d2c114822d97e62dec3a98bf68453492c0bb8057000606cc11484ff041a2caca8f8c3f0a42310a114c095101a032c00181b3032608a423384f50a2d08a621682b8805b30045f98bef005a2fd210dc095098905ee90190f9059640c20bbc003036605e41b8416f832635b4b17828c819705dc0b785c10d4e000c0d9827f25ee0bdc43294af255a1f34065416f82de1a9c00181b304de087c13f805725ee05ec17b8865263209240c98177097a086c119859d097205e40af822908fa24da114c22d186e2e0c1148c3482f7000c0d981790d4e05ec261422d845a08be4f4830f088e20c20bdcd6300060b0cab28865273e05bc35385f300ae18440bd82ed141a1282116cbff16f608a45fe40cb819624da0bdc019132e26141b5896682ef04c46b1416f80064bdc10f8d63049208b40b782330d4e086c13f8865036609640bd8177097105ee353816f098505de064893682df358c001827f10ca087c0d982c32aca18ac12c86110c2e0bb4170816f02ee22d406d82b5045e0f4a0b7c2c30006184430b8d630492219417682e12aca18ac12c821f04fe06cc0db817b02de284c06d822f07ad08b6353800303264c6417b421f843e08b40da433b8f121bd43a1433782fe2eda161c003036609bc2f9827f00ae1a9c29285db05da0bdc43293190322064c9cf82c305d22504098814f18022fcc5f78bfb04860e1c44742c380061a9c17b886505da176c0d982b982fe05e449b82b507a109fe10e939280ff133c545405780064eb41768057000606cc03f93871e720b74982878305de4bdc13f82f72aca21944158ce5078e1ecc1eb427f85da015c00181b300fe4e1c79c82dd260a1e0c97b810f8f6e117441583c706a20f4202bc00305de4bdc08780030366015c13f8179057109fe13f80950436128215cc00305da0b7c15c8249036657bc161427f85da0bdc54b827e859f05fc161c3d102fa284a15cc2ed000606cc03f802105ee18340bf81b684ff1a6c17442338bc62922114c7ad0a61086e2e185de80ff000c0d9805500fd04662e5929680ff000c97b82ef023201fc10d80951ce21f8a10dc8f100fd) (q (ReplayFast.packedGroup 6 0x105c5d3939b173a2e844878ba311da2274461876a921f23fc5cc86d7174e1be4b0e837d121d23fe562801111fe29da497c523100924ae25d8b98921f22cc5cd48ff810e2dea341c96b11fe2e8c3418673174923fe342890f0d072b143418b9d002223fc53b490f974a243c562491189262e6a487c011141e0bc2341c6770d064a3453b8011158923fe12080f9121e23fc562490f85aa233c4388b9718be2dea47fc7a90cd61e442908b9f260250f427084171742352c47bc5531735235e36b8ba6917b020400148b393462e5a454c7a90f4632ca156d0c5055a3fea2d1d44f0b4522665048ae48a5b00fc29693f08a2b0cb49f5851491273e947da82c71f41224665b8be6911b090c59c4887a416217e42f954d23ad2216911811c90cb02a4001485f8932125c81a46b9829a0d8c35c4849807a483a052c017003e029228dc42f0a35203e226843f1f111cfe39f864d101d016e209805a9087089c15088a09057138401144158b8a1052381c2090e05205e24891c8901f192c6954805ab6e2e5a3f1c3d508a20c3a3e7d379191d042680491bf092a4712082c011012a2d02081c10502122d9c08147bd8bb20a023c9c8b503611dce1b98cbf176903160628ce1058113962de93bf1c9d10e635f8438896311342258f4882930524a42843a80ab068402a4227935613920f1c4b1018e078c1134765816611e2307d1fd205a12748ff45a9957e0f5414c829f121d167612b807d005d151689d90cf058e46ea124c0c70909078e2a28486835f0e2c1c08c7a813f24f40f1405580b6218a010c2e51465004609b81310dda00840bc801125e206cc0c88886802300840bc81b3068a092404f802102f206cc0d792f10322016c317856b073e0df40c785511aae4f7c66c8095022e0bb494183d305a6283c1d48a1300322804174872b253633e42d484a3075657d43b28435281a27dc50c80550652004229ec4970d89123e24b8a5a804304c409b802100050c26148912084a73d0412982c51469008609b8020846b14f407241d3891e12548e64055a81a36f4184402180aa05fc01084f70bed073e79f845121bd008602a82350252008422c82ed05a600640d0879305de05f40bf81d3039d08d611a8055034205fc17689f90f250ede621860f165908d601084bd013e01542339365025205f40d0817f012a0bb425082d30f26283c00c81cf839e0e7a0e9c1a10f2605fc1ed83d10e76074c11a893705ca565a010c09f00aa05fc0d0817d076e008409482ed0f26073c422839e875701941ea830f10620eac48843b780aa05fc0d082ed0f2604a44fc93cd05d2104451c40558a5e0152199c333202640ec24b903686670ccc8ee8499240d0cce24e849b23b10c262c68253146a0c244fb41af835e064435e833280ab0d1412481af03224bec9ef809f00b60f6c3b9929500a90086010859d131e264c28f8f80839f0f441dd81cf03a60edc55e96088f3b214449b81b085f70bec88c45aba91e16aa349c5b90e224a4a02ac2ed00aa060208dc2ef0235120624088628b53214413085a90b3e1204349469587361e7233fc2350c410f568b08a4d1576458217dd0ff052244aa04fc4ff013e04dc0d9409f89f213fc04f82fb0cfe027c2e794e285f70bec36f83d507b50bee1a282fa8cff527431743d58dca1b5c17dc09f09fe173c12494e327be1f3a071d101212e0ca48c9409f89fe092404f81af031e063497d837d09f21ef41ea8cc301c600844c4869513160bec4cd43d58f7a19fc40284ff082613e4279880f291e1f8c4d483d48fc7027c12492fb292e355c36787e2901f1ef433f880509fe104c27c880f13520f6a407c023013e092497d94971aae1f8e1a2809f0b9e02546929371244e1f8c7a384c918b6315c9698c428cff13fc20984f909e6173c3de8345013e092497d81af031a063c04a867f101e330c071825904ae35fc3c584a0901f008ca4783d48cff027c9ef824925f61e6c0d7818d0e1610f408b8f95073e489c3928d5b21f24804150867e8f7b13fc04f86d70f79201627f809f068a1c249ef82490f9f4bec3e6c79b073d1ef69ef824925f61e6c3dcc6e5073d19fe8488f9521f235844fd8090869b0d342af867e8f6707249098a0319e51eb66c880e5115d1e769a38c088f2f0b7c50945118a222aa23c6c7a30afd1e1e5fe85551805036e1f48baf090612041b380da8a87150c241477f9e8e202c24e8e688ef3125c246908a89cb3e147bf84951e45066601284e503311bf66b686fc8e2726fc2ae871286330c64454456581da013c2b2476598ee27642018c6a8eb331ac63789a318ed061e64f8a91030e329a381c8bd0ad915ce38185728e9b294c1b192988e8f2ca459d474390465552367d44b0d9e3552393c09912fd1c6e1a2872526e11c4e4df85531a511ac63588cdb0aa633b237fc55d0abe2e32352c6a5139d1b3ea25855f17d11b1e48e8cc68d4b15742a98ac08d0331c449b415d85d2057438f467f8aa62f122e3c5c711ad14ce34085328cbf116c59a45ad8efe16b231cc7010cbd07f633f81fc8587159c16140db8216036a173c63905cd122606384888d4315440ac469b901a025451b4695901a02544cb4693803a2f321bdc25906f515362e4854c8b5b1e2c2d645a38b460532347c0d517ed0b9e173940e8d1b154c5b943ab875621d233ec09d0132) (ReplayFast.packedGroup 6 0x349c12f831909f2356c87b850521cd0cb6139837d0f461d3c48a891710a6232c2be8241154a51fc54e43278d621d64363891d19a2198c9ec431999f24a6c35d821b0e06128c1d5429d843e0f9c008880d0db61b2c49683bd1401094e1cd941e81c70e6ca0f81792c8e06341be82451172072c1f380110e160f3410f80e317e62a04601823f0f4a23ec43388691076236412983c714020aa433c867717d626dc5fc425398061cac3a287870e9d038e10f8179048a22e4b23818d0e160f34391818f2cae072c1f38319148e50fc1d985950e8a356416e825309f20e1c25d80e3041b08346148c5513223102106c5531379038e1be80110d2a0834aee829d01c5094e67c837d0d764a6c2a8870304a657ca18cc21f002220343db817927be0f9c36d86cb0e3a24b40a682ed077a0ba214ec64d189631544b48c2c814f029c6054281892a49f405994ce84230c6c1e3415797ba2f8208cc3d5106211040324101864e055a053cd6f014e148c33440a7981a1b5c609851f15ba303c12281790eba30241be89a281231e041b18318811b4c143c18ce481130ba438f821d045611ca03ec22b0aca261c02393de80bf017c37690b280bf025402f910500fa450c09b8f61011210f432d84f122ad022603e914300be441404a808d2296022422a865a811302348a5807d2286114c8ab805f220a02348a580a7011201f48a192c7012244c4605832909fe4172046c08d014f022402f91050542029a046c1010646018401b80890022045c04687dd11ce04648ab85b9083a385208cc08900be1a4c88241018112017c88281170202029a044d137026e141c7b0407d80fa452c04484430f5902263d6805f220a022414e82a1226e029e3499156811301f48a5806102623f942df8095022e163c974915909324a0c8aa407d82623f94202805f220a17bc03e80a70112116422d91570bc23d84150858f22b2084424c915500be441404a92b9051a1c1417281188423029c044845922ae116c7b082a10b7e045ca414089814e017c88285ef042202248ab81371ec20a84617408982623f9404a80891925084602f9105259204c47f2849b22b212648aa805f220a4f3404a81190a1e0cb208cce750b4a1992053c7ad089a454a044c2cb2ba2456202fc137022e3d8401b8281226e017c8a185bf01121f743ea887f1036131c82e81311fca13f410891548113029c8a9405f852600dc02f811910421f6c04441198b9e117c92a8fe505260e8c3fc87d51c9e3b0c8ac811920b9117e22f9152874700dc2e784f924aa45547f28e4f22b20464279905d22a207849a842819ec20a4c01b805f0022045c140915709e2023404887d30fba20944738e070a8e0d54a604281812a1c94310843d006e017c08b8293011a1f4c4128011012a39d495a85d505020d541d1832324e6118c8ac47ad826e3d82349c0950bca4ad222fc29d006e117c22991570d26452a34bc37d0005141e1be88bc89e311448a94091864616e4048850722090246048811711e245641918e53104221f43ed881910820a8401b85b90d2e0d541af839722622fc48a88dc52296454c5718453228636cca63849720ba13c48aa46978646394c41087db054200dc67c8dc5229502461918e5310421f6c1508090898f0a4425244778946131a0fdc6a300a611dc3fd94e70d2e07ea053c44d014d1dae3b5927a8f4f011c94344dd80e23c4a13ac13704e911262dc82a11c26112426e47958b721374a754779809649ba3b5c9c519151b0e03c939e88d711ac9014683a0e6459c19490c88ce3203400b801f29ce25b232dc5c513c9166636187792106124484044e392660bca261c03d1c822122173d44f05ce0532072d2c501ca082a239c04903610bee88c90a705f50f0e09b800282eb1e4441f84b881430124050819f02e9055e1e1815687d716642ca9566871b012cb004387a4aa538c317421b8436130a10fc01105ed024e562801105ee2dec10f8b9701262b140088a770f62213c5ce8387125e24aa10fcb97158a0e145c9821f07222e9210fc6fb01ff1b5c51e4093958a020407f81b306fa024c5cf821f070f2e945cb8b9b1346235a07fc093173e2b14341817f02e205f45c888bd06fa069c10f8ba507322dec5c98b97271621ac42980ff2b1251fc5c78b9504e6199c50982e8843f14844024093958a087c6ca84f7158a087c0c988071ada024c04081b3073e2e5c1be891d0dca51da10fc8ff17322b140498ba50102004453b841708522e7410f81b306fa2e5c5bd8c5f123a21bc3f888a5282e24445a4421f91fe2e6456283871746024c5d2819326760204008868312d605fc5c883eb043e2e5c5cd80ed071a22cc5d38929123a114c2a8817687d72b140bf8b9111fe2e642148b9d01262e943d4819308e60fac3ca83e907ce2e3c9cd8b93172a19c495f8ba088e72e5c56281a706fa23fc5cc83871746064c99d84e3002225ac2398b9b0ed6196c4d18ba68ed7069c0be842d0852114c27b84fd260205643c488dd0f590e1e47f8b9901262e943b5870517261e9c5628193002229dc5cb8387123a2054437886d0fe21fd45ce8429100e23dc5d047f591b62b140088a77282e51bc24e8b9a8ed72b14a1e8417002229dc47f8b9903264b7c5ce88ed113a230c9cd8ba10fea2e6a049c8ff17322b140c9801114ee024c36b86f92ca2))) (q (ReplayFast.packedGroup 6 0x1c6e23284cc8e17027404c88b512151c0e1be93b1159e1becb0e405f816202cc02f458f8e361d8c2c74671a18a126c869416d848a00440b686708e03004c00e87268dd308fcb0246e39442168a0f9c011101a004c00e818f03e6242a086c24500222034115806d021a1e4a239c1790c5d018e031844b101d018e0318447088a3e0a031c06323850cf619e8156825f064c122812f08e64af2368c14d0e72196a164c89305920b2c81f46cba1263ec4165904a8cab0b1446f4231846219521ecd37918550c2636183d882af2f840ab83088d8f1b2c148829f22591b0e3638291053e3f6a19ec6c3067a1b1c24d86cba2060a6485546c79f960a647db46c3909a126c1ec433d85220a7c7ed849b22590bbe177833c8d830bbc4dd415d85de057235fc2ef116107c617781f0811b0bbc04645a385de168a35cc2ef0d7110e6177843882030bbc08046b385de2dc2062c2ef01891ac61778cdc80430bbc010464785de191a352c2ef0f6519fe177867e8d030bbc34041f385de07ca2fdc2ef0bf5127e177849e8d2b0bbc3be423385de08ca349c2ef19e51a3e1778afe84030bbc100468d85de3382330c2ef1a6518de17786368cb70bbc5d7464585de1d020aac2ef02a904d6177813482970bbc0a5463d85de1d82310c2ef0d81183e1778a3a8c0f0bbc50045f985de274a03cc2ef00f104961778124811f0bbc047400185de00022f0c2ef0d7d162617785888adf0bbc2b744d185de134225ac2ef096911be177846e8ba70bbc457443785de10da110c2ef0441075617781d4829b0bbc0a6425792ba095a132c2ef012a203413282288b5b01cc789432b88c2000a192c325065641ac831844120c903fe37d85ad01c603fa2d6c5ad0a0d173607183d28b5b0ce49af45a58f1228c22c7c2ef14de1d6c38d40ef85de4e7c07786c28af716e42fc4565847208ec2adcb3900222a8a28dc6d10dc616c20dfc1bf162504be1778245025d0fd60c8801a870718f45a341d3809a074a03ec31700fa0e7a007c49903c2003a17fc5bb091a20bc46f424f852a17740348045049e16ec1fa8db314ba146cadd8b7d10ea19141638881104a204c466842529f21364626838305fe062c41e8d668a8f0b1ca5844dfaa2a137a0b2c2ef02c9150e3a38b628a3716dca1445078dae0f4a27dc1a91abd05860a0816089db18a41b5433d867a1ca2273cdb3081616dc86844db8af6414a211cf9d240e114490143e9968e021c53643278c6651420e9c07308ae49ba0b2c12b0ed5050e2af809281170fa43828264806b050c7e580590c8620a4193901d1e5a13fc7d980350115050e0a184ff1f65050e020805910524074321808a80c301842238422811713e427990370c1e40cc0a185050aa6157c26d952502c501660e9848d092a022c80984f900b1022e1d6805983a6124490081d30922016424a8757206d016602c81d3092242540208495206e12348ec825d0b9e527427994f1087a114c8fe8f9b23ce050c282816500c238dc191919106561f4c3fb86bd2372255c04581631e8e045c0ed8dcb1c0101660e9848d092201648ec933f21fd016602c81d3091a12541d6901280b3074c24a83ad00b105960a180350a0a26e40b340599f96016419384ed09f610f42298f2d205a3ecc819901d0286141471b87f702ca247a0e9c4e7204e12748fb864309f2074a278c69d0999139e09880ed09ce473424b820923ed139e27384ff2119139e27394df21e5139e718820923ee076c020949d09e647cc22991ed23be050c28281630aa6549426d41ed8b7a07b2272c5bb112d137e2db95a68333005c0cc44c785de1dea04bc2ef012d079617781e481231e4404840dd826e03720fdc13103f5122e380851a88c71014448445f818e150a22ac78f0b59110e0fc82ef0dd10a2e1218ac90022198212bc25705150dae2dd836a883b2b640088a8087cf173465a43bd852e024c3478a80877309144b643b3891627321d5c7a90f623442184c30921bd003e01d840b10fe2004296800f02c50e8e273894c83db12540598e4f03da189c24a82cb0986156c27243878b722254920882311d255542fe927c865b125456843278ba653c218dc0472c850956951859502620954033807127b6098400d80ec863302fc028928e85cf1574665429d885e5982078c0930abe03c213ec225043a082a129c6b30aba1a32108c4df05ed08168cd84ef233d05761228011101a027404c81a3040225b2071c3c901c605e41228725036222e4115831b01c6072c008880d02ba183417b415d8b860f9c4868a2481c709140bc88b90022203403e81b1260a08ac071821f2a7a1bdc303894e822b00443d340e383960f2410840dd88c211d2060c2df05d901f6071824502f203740d1860503960f9c38e872300fa082c06083c70f1613bc1f182ed04360b8c04e815c81830304173407d81ba004412281a30c0a0f9c03e40e38d7a0374008824502f222e41cd831d077200940d1860503960f9c13e821f07c6045433c8a0081bb0f3412980e302f2591c0c6818f2cae4f7c1cd837d048a22e40e583e70022203438e870b0e46087c102829d078e294c395878b01ba1b6c4a78d5905da0ba419383190aa21a94280820b070e033425d8713047e0fb443787f1023e03e419689910aaa351a196cd490aa6357218cc37d123a33e4385832d1922) (q (ReplayFast.packedGroup 6 0x21604a8a7d01f2128c5e087b107be09045ed897912fa2e145668171179203a430c8bd502fa0204041808503424e2c48e86e910d621bc42989a71762069c1cc8bbb03161bcca3f94372b12062410b827305360a4c17c81b9015e1f0c3e281c50ffa06042958163249642349c38a4a834f269c2a881b325ee1b5c27b85ab004506861be83852c3a1bec5dd417d97b603e4200838b0dbe2ec20b8c0f90f622b340438ceb0802147c5ea816f86fa03a45e48135045e2f6a09ac6f905120682074cbc1026a2f040748bdb083e068427b817081d32f0447587ab0e12004453e823f07de21bc452816f082e10a40748bd311da2f620b7c7ab002229f411f83ef10d624146ca943d02de17ccabe416f8dd61c5209acb85026a0df41c88bdb1176068209ac01114fa0264040813517a650cc214879102de004453e823f026a2f4c3d883ef10de1fc40c98401117e03cc5d484b90822201c96d417183664bec1be8bc1123a2f041be81930aa24fbc01186d701d2365427986a708cd03a65ed87ab002229f411f83ef10de22944658417085a10a45e9813519aa2d2417a8081175211a42a8817125f62e140749655004503a604081b326b6004453e897b0dca08a404580e882e325ec0be817102fe199c18f81a700050c7e2e987bb07a106865ec81a1119e21c40088a7d0f5e581a0d0c01114fa1be40d0938c83ab1be448e81a18eee1b5c0114135847e03e442792dd0e5e1dd43f48bdb113a502c07340e9873e19e40738cf912f6020404393df17920ba49ad86b080d7086403540df86fe34e4303405f822e017c06f407b910a0b52027c6a701d201ec09a821b012a0ebc075804f00a6270c78980030f6e1c7430382ed120620442a08692826b03a404a86df00f6203409a80bd07ca49ec00141358db61a8c04a81350e3a0cec18d8002826b1b6c36b87b7012a539c076961d029a173422a8443026903a604a880d0ce502ee04a80ed0d521a7422980e9017612ec22c845b00f60bb40d09657067d068604a89c3065e10ec2f585e10342591c52083a4834308ac1a140e988b6000a05dc45b0006080c04a834b034101ee04a836f009e01ec25d831f1cb2372c0748513017202ecb0e834b03a90c7e101836e80f71a9c3db809506de01eca9e834b0406068203dc80d0dee0c7c03d8e5886df104ca4e84130d3a1a9c3db8095101a0dbc38e86d70dbe1b6c9f183d329ce296494c8d3f0435104e20987b70d3a116c04a880d00061c7436b86df0db629641e944138f6e1a7422980950dee10ac36b86df0826539c1e992990d75104e04a93e287431a740a6436faa7a1f84001428788961144143436186c211342258f9e86c347742288f84839f12c40e7431f8f121be421c42bb93fa40742238f2c84f33fec225900484b701b425c424b982a147c2918d4e845b28bc87e41a1809e068411641398e92106209ac095101a0f4c2d28d74824b1a7c2b7802505761a3a047c6bd04b61d6c3b1876f067251cc04786d7026a0c7c1258011074227741b0812504f2104c27f8a4507a20c5c49c81390d6509e623385e10001092e18f83390ede1db412582790c290c7e09a800284f31b5c37083390d7a096c1b183a706fe004449684e2826b1dbc19c876d011e04dc12586152b560c5c1da86e1278e146436b87630eb61af412d82ed0ae61d3c114837f0c8e0db43a5871f04f62d840bb8abf15f5000609b8467027204a425e800109aa046a047c6d70d7a0ce4047925b28e61dbc3b68615049600441d08134811f1b8418f837f06de0d8c35e833928e61db404781350495023e18f86bd06720dfc1b7836328e6023c09ac1350005023e3b685190ede0ce4ad583b5063e0dfc1b6836f06c6023c43282790a1a000c441811912462afc5478c95190a326c3ec89088a1b174419c826a863f0bb412d893e811f0ce435e87630eb635b42f0870506fe096ca3986e1127e09944a1850d011d04660d7811902a5092e19c824b063e0f4218ec493093a3e4a125c33904960c5c2e786d729e20e7c001424b8b9e1af412d824b09c6092c35e8339063a0ed42e794730ede1d8c3ad825b06fe290c279836d1a5e494c6c8874b05e5092e35e8339063a0ed42e794730ede1d8c18f825b125a0dfc32384ff09e60dbc69792531b2253c408d81b30495146618f80ec824f049c95c431f879e0f343b1875b063e1ae417b86bd04b6146218fc6bd079e0f3418f94e70ead0aee16f82ba8eaf0f3473c86bd079e1dbc18f8017003e096c1dc8ea5000510c6218842d04351d3e169801912651a7e17089ae81430284176468d873a0a1425045f1844a1dbc10544e98e0a0dfe3b1875b0299077e3b78ce880df01bca2441af99de077c27480ff035e2fcc1bf8bee8b6301e414644e997da31ac67781df070a03fc63344b5847a13a49a38d131542513427a88c5042a508a247c2e7091e158469a448f85ce2f220e0c96f042a07021f2c71d0d1a1ac41f285f088d7123c235449f85423cc2221c2ed0a660e720fcc5c3096a16c20f7c2c71c2501ee03d801f009e07bc0fc849e83cb07942639453088651222f2c4650bca1a7cae84747895e086a2d7c0d70125134635185ae800f112c00341a181d206840d384d0888701bc03684428e8304dcb1a472780e6116c3bc47259c0a48d427247238b76379a247c48f102e475a235c46b23a5) (ReplayFast.packedGroup 6 0x7ac0238f132c8610f417f91aa83d7061c09988bd1eea02242c5813702460bc416e835b22720b4c8db8609236a467486685bf008a40041648d71106648ec43e881911d2102caaa85fd0a8d061e04488bd1eea04cc091919d0b16433409b832706ea015c17891ab227240041698655106621f40f541238d4604cc45e8f750112162c03882890d4e1aa48da808d0246011c59582c9030e324c2ff8ca6830f025425d81868247022445e8f7500e204cc2c586a70d5202348db80950d0a467486680452c3649bc49184bb030e048cb21835b216a46ac246836a830f04cc45e8f750b162cac16481868513025445e8f75219a0aac02382cd05120b6407542cd917a3dd426e8088855746dc342808920020b2447986290c4e44e413891aa8113022409988bd108d022617282cd219a04cc45e8f75026e022442588f1236e4674311882110fa0aac489900085570b9416690cd026622f47ba81370112212c8ce8623104221f402288f1236e011cb2182aa85cb0b3445e8f75026e23c416c927b1655022640684650d4e27d453488a7197202942c982f11ad625142d1808885b32cac05e835a859b22f47ba81330b150b2645e8f75026653c4ab742ab881e46aa144c43d0cb109d611f80f912ca5282117c3450005085e1f48ae483f709140bc949683df064c9f741eda9c6000a0e2c51f16d906f61648893209e0b1482f41bb80b2481a0d3c36509410686251821a8313538c2ca8e0c80ff339c1d3406180fe0e24030417d817a08420b9c22502e504b607b81212746526208bc9270f3102ee06982cd25fe20e2030ca8b15520e1454f40178b7a0b2c261400b8016005c27c906e802f005c144907c802f000c00b8fa9025a4f8c0054017917a003483d80cd0c863cc400b81a70d5a09d43938375031241c200bcf31026e003483d849b007e16ec321801720e6017c83884410e4621d443c923b0f96009c649905b06ea05f202fc45b0e8d005e7988137001a41ec24d800b0aa2189c00b907108b61c9c821805f1c0a128cab184db11aa23ca02fc49b007e49041c388750e45005e059849b007e16ec22087230a5a21d443f92410fce11e47029231037a129c404400d8d4e04d2005c0031e32002c00688bd00be3cc2006d07901763ea4006906f0932069c821907b002e3cc422785e8802f04dc00581ef0999002e00b907120f202ec7d4800d20de12640d381ef00161a1435186a720fa41ec0dd90432b760dac26d8627084e41ca00bc00d20de005c21f9076802f02ec7d481a7001a41e48378499117a3cc409b9043034241f400b85bf1b6621d443c923b0f9601840e284da80c341e405d8fa9001a41bc24c90431b6621d444081ef0b86085a02fc1370e35005e29e9078801b02ec7d481a703de410c83c805f20fa07ec0f69073105241c400686850d4e41eca7984491e61003602f907d208602ec7d4907903de07ec0f69073105241c472788191102069c00b907b29e63cc40068ea3022e11da00bc05f20fa410c05d8fa920f207bc0fd81ed20e620a483883f71c9e206441288810b7a09342e289e5082a48bc82980171e6253e42ee84d9045e35340309076845f0d5491d86291cfe204c1d483070d560c8483041fb845e1a9c0fd422fa0f653cc24f41fb8b8a279491784aa80bf02ec7d481a703de1a8c76c805f198241ea02fc1ef2c52005482d81a11e6202ec7d4800b208641e470988191042220492087e503f641cc24980b700be11da0fdc1a11e6220a4a0c835320e1069e82182cb034e41f20f7c003087a02ec7d4800b20860684230813708ca05f483781772bae139c43a887924761f2c0e2c1a120fa02ec7d481c5004f49c40138d70817707bc837822f087a0a2483e80bb026207ec82180450556011c232817d2c8641cc178924305a6416c16382fe855722f479841fb845e0a2400192a504aa05f205dc095045e270c05d907103de41bc83c828920fa125c353907b0bae1a142dd843d03f654eca6f904309b60b1c091905a851306840014275889e1104798872720e108be09888bd13823cc210bc6a713ca187482985e320e211dc65a41fb8b76101c43c87cb0be6194c27294b10b0e41cc82d953b063209c426d41efa93a07bc0fd907c83df4e1483d845320e241dc2308f3103de35a4279907483df04c4029928720b64e1483d84611e62222c41181ef2a1e410a0eac053251d07161ba905a83434c7c0e2827509b6197483781a1026e1a8c26641c5a63e410c1ba905b00ae3ea416281c50bca41ec038865d0d463b1c73886650c6218cc1468a3f0ee2485c4e841c585ca57520ddc44b20ed069e1628ed920b50686821843d0b923b6402b832720b63ea483982c52b7905f622d907108c241bc21e907d034241f4829907b208605f412741a1887a1184837845b20e20624a6f8fa88313414c83d849b049e3c64821417d89363ea424b83ad20f105c62e683da82df1c741bf86c90daa24ca01cc03f0072011478d41638f620e3a074c6d701d104d61e182f681d30f3c5b040af83760aac16c4085826a02bc0748bd50a42021209acbc111d60212074cbc101d205bc56640e9810a03a45e493f3178103a60748acc815f4de45e04085959a087c5e095b7010a2f4c5e08163015e2f6c28f8acd026a2f520b1c08517a62f045ed837d09762f2428f8acd03aa2f52057c4bb1791))))) (q (q (q (ReplayFast.packedGroup 6 0x641ce809b074d01e617b83cf00f2013c1d3407983fe0b840014021836a08341e781b5048a05e410682f70f6a0bb416980190aa201e403f80c525b603940898411020e330c67492130b82165c39b826b0dae0dbc0108283266204cc2cd84750d4e04640bb4107a55e19842cf8260818b06d4106855100f201fc0b6824502f20bb40628107008e271c333846102a9041e17b8179009e258a062c1b5041a154403c807f02da0bb417b867902f20f343da856f0c5e154417682d3003205cc66182f70f6a03141088071020e02744a340c58aa2330c0e4817919d20b4c00c8173079a2a0c0df863506ea167c2cb85a70dae1a8438394e302ba0dca03fc551048a05e41e682ed05ee19e43da82d30032525c3ae8165198605cc0ae807f020e156410880c5073d041e3af86110d4101fe90992db011634f203cd507079e01e400881790f8e0c6c36b896280f3541c1e69315079e0bb41698019243e03a410c893f048e073417681070236025407487390586487c03f84a100f2067451f92ab00890866176873905ee19e403f80450dae4aaa106c55d043206d42a8820d272e316457889b503de31443e38521009e05ba10cc0110aba2bc20dac6ff0abe2b0c2a88b890abe1b5c1118b83036a138410c42238abe1b5c0b78523194908665c084c92b6d06d64b394ef0e72152c10c822302660df436b816f002229d412086e508da17dc5c34133836a06c404c8132805f3a94645804d00e200ba146c551268e2fca0c6c317031908260388210831b0f4c17682e305be1da46ba4115868a03be071850680a7004419f8002800b00444068245058a014c1dc800500a20bda002c00504120204008880d00a6091416283b9019a251c1e788f52cb60d14115818d0326045445b828d053a011407782c7041a1b4c2a4834b09e606dc1db42c780220334040829d101a22dc1a283890aea020417682111a7a09cc9ce8ec7054e46bc8de849118f903be07791b8853b043c0308c4f071248942ae811d165e1fbc436930d17bd0a3610f961d0dba1a8c19d40ef81de0842002c011051a0bdc008880d048a0b1410480530772596c0c688b7068a020406683cf11ea076c191804f053a002c00287fd10f6118447891b123760ecc8d1429d821e0184627811d071248943f5855d106e2cbc14f82d0851b00444068053048a596c42880ad058a08241dc818d116e04540c9822b068a23d40ed8323087a0bdc1088685009e0a342ea84610b6a190c0aa8527053a313c005800504a21fdc8cf91992482016a14ec1b721e20a742cc4209868a06ca02dc49108f1014e12282c511ea004400a809d2cae4f7cb27805b079218bc029929b05ee084435486e280b7027418f820900b50b16008880d0e0107be0e681ee84d3200c16282c705963faa048c7890121095633c871e80a309a41a0809500a203ac05c92870422095400143898f622f1a1c3d35b011608a200bc495002d09fe10e85f0821b043413f42ef8dee0bba193c015064d0c7e1a0831e860f118c183418988ae06220ccc1372c3500ae015819880ab068c02a40dbabf6036a1b7c1cd0d490d6e363884c86870a542bd4325857628aa0f1c63703c50c4e0c8877285c304ac310425984b21a0216cc31306e50a460058291053e0a6481e4291a09a0a4482a429d853e53fc158412380222034091809d0f2e0f1a13ac32513fd094e06e8a9501b229fa0f4c4f5289a08540f488c4842f048c97b416f985605bc62d93470aba310a0dfc2e105821cdc0a6416f82de0044577416f98562a2c9a38c431332157c2a98b8b18a6541c90f8c2b08d205bc60080d704ea56dc62492ab186611f4385800282df0df46218c2b07b2268c48e8c5b0aa2154c62981cd2a0e487c955817919860f3cb228962826b223459c81bf16b604d45af87a102de4c3443488d92c42338a0b7c1bf16b604d41a18b5e826b1b9409a895505da05bc1d34135826a06fe10b870316724de459c938b10de232c10b87b1012a29b411f829d1d6e0d6c2be89550aa2094ca1784e10c72523c16c86e7037d0d6e10b829d16721ec404a8a6d09762d54427808100061b941d3429d8dae2ce49c5829d0aa2519c12989550ce61edc36d86df009e255457d83530f121c744a293cf0c7e0bd21a9d29907a50d2e6ac854c853b21bc4658b390f620254536823f0af9085e5a38b39042e2d749d893f2842f02543538217053a086c0548b3906961b7c44c434b968e25549bc891d12b6018c36d86d7085e0b6214ec09514da2d1c59c87b112aa07b41be93f326f224744278b5d12b62d5436d84f30dae0a7416cc25305b2519a1a1c64915f507b619585cf03d902460488d74864f009405e871e863f012c001431993024062093c75b0ec6183c0108126858b40e4162915e827b04f45298486833f0e8c35d40398dee183467e4033807236f479f80331f7d01be0cf806e860f32dc7df803b20890be633c86750cee2d5cac740af9076216c05742f589a21bb455f42f1991a025454642e5993a0ffc64242d98e7a34ea166c45111350aae351833c84b701cc12d4289a72a00440d9806b08dd07ae3ec817f0eb9061e09b932e82671afc49b4123813202743dd40dd81aa16ba044ca530905011645e8f75011201c406e8187236e048c8ce8133117a3dd4044858b219a0114038813705e20b4c16e913906b6) (q (ReplayFast.packedGroup 6 0x12dc0df81a70ba6004419e8c33059106fe0bc806a834f174c1258044833f043404a838c821b02a410d86770219046e08d829b0971043608684b905ea1f1c96d40b5815202d454d806b0d4602540e9838d157e0dd40cf80110bf230cc19e824a833f02a43518095071a2afc1ba857903a61f7c05280b5001610cc7fd8fbd03ba3fbc1da86a90b1102d604a81e50152069402481790d4611bc0bf94cb13f22afa053c6a7004753cc01181a701521edc027809509e2086c351880d0d0a54f4456930505de1bec3f084fd153612e40df80e303e6091498a85fb1e32023436f894f0ace189405385a906b6055c1b88308814f30bc05382750169008e0cf80492a7a1bd437d87b7009e02a44c6930505de069c04a84f104361a8c4068263270e49bc12d86d70db6253c999847b004609a417d8bf6833f1edc054930505de22b404a821b101a01ac05286db033d069e054809509e2086ca9e87e1034e07040f3825b0972096454d41e7a62a038c0df41c1aa7a1adc98287b705de013c35181590db64cca0d3d53d0fc24c143db82ef01520254278821b0d4620340d38a9b0972070428081e708f6253a0f3d53d0d6e22b404a80a509d50706a9e87e1012a1edc278821b01522a6c25c81bf03e6023410841bf97ca14dc98287b705de02544068be50cf6253a0d3c80d034e19044a741a7844612cc10440a9812a02a20cdc3d513d211144184103812a0024081806082d7448c8ee917b04ee421a0b4c06508960f5208ec2f119220474120922327cd054e2108d70827b2fd49f98bf28263324c64381e7194d04a65488c93010e2fda08fc23b1839026e5e78bcb0a4222aa004c15318ba05fc5b5819106fa047c04083ab012a002409e81b1048a026c0b4816a823f0af40048c5d16d606441be84c501360eac04a813d0abe07040b5409b97060e445e74009812a2a8412083ab1a220024ac8857f11921fbc6868b6b18ba054c61182bd01362efc3c28081025201ea04dc6ef0482177c15184d680132dac62e81531a220eac00482bd06fa047c49d952f1a060eac21886850d36026c5df88351909047e351837d0e2235b40bf84af0366074c2d686a7053900261be80091a16047c6b69590823f025455080f9048206441be857f19d6232404087ef098a04c408f416bac2a2fd209eca8707222aba09bcccf179d04c61f08c848253035c64241058a7615b2081cc4f0a2e035418c40cb953604ba062c3892449026e086812e80a716e44604011848a17e4119400180a60044000813480530b94049400187860254014809b06fa031411782c5026e0044098839d025204f410d8105053a000408184af01960f02082c13d043633d4008822f073a0254082867e827b10f40f88001825204c406282c500020a72094c011045e00a41be8131012a026c06282c5026e17cc0948001027a507c421413d85c22b82094c5fd15b100060148011045e0e7409880c5058a04f44438103097a492c0004103843612bc25f4001802208bc1ce82ed02520b1409b84bd08ce040c000845f0492051410f4103812a0bb41178011020504f6008822f073a0254176837d058a04dc2a895f5097a119c92582350002040e2f3868c805304c40818029018a0b144434103812a040c01480c5045e159c098835d25b6215c4f4826b24560f4c0fb84a107d6005409e4105825208bc04a84c11a72069a014c10302d6159c0144103845e0f6a014c09502061cfc430801103362d141598105097a2cec336869111fa00a459f419b845e004409484c103360e720b5c103018a0b140b5855d026205640df836f25b61bb413441bf858a0314081855d0262056411780110566041425e8b3b249619b4134860b068e325c564416b80222d12081c37d13460dcc1be891d0aa603141a5855126f2268c12182c5026e0c440b596030bb619ac2f9836102060dbc6ae84bd1a81040e1628137002206fc25e84670626492c9b2810305d10dbe117836e86e7192c188436f89c2523c1e9435d858a04c444d434b858a04c4350422f826e08ba19dc46704350c7e8808fc90936437218bcfcd054240ea170c2e117ed0c4e188816b0cda19bc65d4311802202545bb42e180322472168c25d05960c3c1ba95e2858f12547c742c5858a014e09b86d700a50b1609b82c5045e0f6a162c13109fe04dc27c8935045e0f4a161c843053b0164a6441178f32045c48c429b85ea0a0e1dd9314848f199c4a3811a828f051c188417782ee23c40628176838704dc0bb8e11050605dc12381c28447088ca2442478c66091c26642838d4605da123c4bb1145088e0d280490352004440686bf0966052a10fc63f0e9508663388fbc803b007400a955c841b0064af941f98e32000c0f8c6a70b1d07a61a083a6838b1e8c2ae8562837f07145a941b580e610e20cec1f90e424ee20c2c48f2bea12d448e8bbe82e70b8c3cd85b082db15840f441338476155c5d541198006027408c8619043d046600180ff1ad6026408c880d0f061c7c1748025043a1e7208cd39d0119041e18994a481cb01246a240a3814651240f88184818b1db469b4035806a40ea04dc21f160501fe70185de80430a8c14d835c803306d4106801900420f0a03cd3a1000500861e780110dae0e9a00cc1b50aa20834010801911e201e407481ed02ed00660da820d079e008417682f705a6) (ReplayFast.packedGroup 6 0x1c1228179101a026404e896d0aa20de2039c007048a0bb400292d502f2025440686a300222afc04c809d05be25b4509856b07a5001e04a8c8b24b201cc05480050d4612ec23080072a3e31cc0e140078d464b54054846508c21efc22d8095191649641768045087a001c57d8ae51caa2c4c17a82ad04be0b740ca8406800f02a4232846108b610f435186850e1254f457d86fb055a00b40038a5111dd01ce00286a70d3a1aa4017cb61029e4c1422e400780ce18ac55f4005800e02540178a65012a001c36f802f152a1a14178800507221072002c24502f2001c36f9379123a07ac2a88004805f001c36f8073005e043c054824502f223d2017c6df0152091400381eb048200bc04087cf26f2027c3d482d50af20f2467588c919121fbc16b812101ee318a04fc09f0f9e4de463d80fb027901ce00386df005e025440686a30d0a020425d846100e605e41228a9b00c2001447a810f0aa215ac022891d023a084463e924b242101ce00386df005e0204039949528da01140748afd115233aa039c0070dbe02044d28afd15ee010e120941b25b9001e36f802f012a2034040801100865254003807300c203a4a7e816319d612ec2a14073808a001e35382ed030602544068011008601846458ea5005e525436f89070d4612ec281843d03b6002c003955d04aa0174039846101d6492ca8f80a11e320ab2050c011087a0c8c35186cd10e6348443a81411102028488d9291234d0286008843d14a2109419c9164800f002c19181db0062011c026804b0f7e0ab40168abf000e0f24690887f0582050441185a7064245b47f7927f217501860bc80990195014635191a3057e0144ae0404380860284008824502f21b7c04a8081000a23d402285510ad60182050c011008609140bc86df012a020400288f50aa215ac050891d00c303f403040a198fa0e24912851080870044232801108c21b7c0218eb71e321b7c021802f0ece0284351833d2555028604a89e3008e3adc94394e704aa0f3c30b84cf04dd010e02280110e06011407480110dbe1a8c04a808108c2010c42f80ae80871a8c04a831b27c611aa017c02f048a0bb404a880d00e2028404081b107ea1a9c13085ed2a7a03140878061008600142b5855101fb0e249128c4e818b00bc1228095101a01c405081b10d4e09842f6953d05da0dd417183f51a7a4d6409780b509ba4f8c00240b5808a025440686a3131a2afc3ec809d0976159c240402f8152014c21e8095101a00bc033818706ea01c4050832303b61a8c0fc87bf016a33a406280bb135a2482062c20f037a094403240b58152014c1e7806705da0b8c1ba80b48177011455f946c816b154404a80a90102116c057804505ea51b42778514815f083c0ad80c52761014e03886190f6e0232011c1371a2100463538023138e010c3538011015202bc029816f016a081c3618095001201dc0308c1701a605fc3ae82450a2d02d605480110d4e02bc04a8593138e2034025933f270e242c05a40af808602a49a58bc30219014e04a8593015e1a9c00880a9101a0204004807700c2014c291807b21f6034c02593871216145a057c0a71e32271c02186a700221a8c05785a902de1c444f440af81fa014c05780951e32043400880a901020aa4176806104820b7c354806b0222145c05d855f189d04462c983c90bf21b8a07ecf19021a01dc00840af9e3204340088351014e01da029c9c70d460974057835100a61b2a057c25d0d4e1a8c0af80fd059602bc0299204815f0044158881b0f82207c42c88210ffe206442088250b72097402186a30d4e03f4165835b02be0c8c342833900a604442ec86030e1e02bc8c7411184ba1a8c165835b1ce6443a07ec15f04ba271c02180fd00a63f6207ec6a30d4e271c12e89510022010c36180fd06720c8c2528819104a210441087ff103e216440d87c10d0a1764301870f015e1c447fb40fd8d461a9c4e3825d12a2004402186c3094a20843ff804106460ce46ea8ff8815f01040a0816106ae209c3de830d072603f40578867023d014e19c8323138e010c353801102221a8c342829100a625447d18fa71f6617641ab8711072a180c42c88e280a71a8c34282cb007a415c029909882231a8c020811105960d6c08b8e73028244b44eb816706ae161456341178d461a1488780532329044602086a30d0a1b0c4a894bd02823f447fc80538bb21c44029410d808602a49a583390d461a9c02180a927ba1e049a5857906aa271c08685a9022e20c408881a107cd044635386a3008602a42bc89c7033504361da9267076a049205ac009071a018428b80d3063101be291807a808701c478980950c221a9c0118095008601c416e859326f9010e351874100221a9c004816913d100464e380110d4602540538045008602d435394f3008a09e417a8e3d2a3e02140698523156d010e054806f034a087410d86770946029c0088095097253cc17a81ad008a002c49184331ffa3fec80282710086001c2d08fd280df01bc05380a90d460254022806b153611bc2e981a70f3653cc17a804b186618ac353833c80df043410d867701520254406806f0222046a086c0950e1a02a4351810d002a012c55f944f0eba01cc3548438821b0254b004011815205e4122810d00221d740c44011821a02a4351819f157e0dd410d80a7048a))) (q (ReplayFast.packedGroup 6 0x1e8c33486d719a10376342809e815b037405640d381a6321a0cec43d012d066e220824e81bf1c7406f407d862a01f20c7c17912c505760d4815c82ab1d243894113887a027c041c245010607dc10d867702aa0e5c1e783c905da044c10085f9031e1aa40cd84b905ae16c4185860e8337159c34a415584360f8c08a808303ee09143e640ef8d520e82041c19d02f209140cd80ef010609f4808821b0cee0e7c23994f309d205520cec3cf009e05e4122820b039650b20cdc179048a0f4c0e5804f0415065e166822682cb3b6417a40bf82c6021465380d3017d0526a8e8461053904be55c84d2809f027c0b28e310406013c097834512c504be04f86a7009e1aa4176812f02ca38c41d383a50662065c115810b05c6044c0a481d50675065e04f82ed0cf219841b2836902b60c9c2d1419580460e7a0c4c0592409000600084ca816b02d433e40a9800202a2057c001015d04a60008128830b02d41234183816a06720bec0b5042d028e00080a282d302d428d4167816a0e1a08cc0010231058e0008252804f0004013416180020ef20afc0b51341056e0008210814b00040524055816a01520a8c0010cc5053e00082968297000421941418002149209ec001059d04de05a8228825f00044e1412b816a11fa092c0b518c1047e05a81d0823702d46974117816a052a088c0b514b1006e05a801a821b02d40a840fd816a252a07bc0012c0103d605a886281db02d42e340eb816a2142074c00105e503960008a9881b3000454440cd80022a12065c001151903160008a94817f000455b40bd80022a4a05cc001152102d6000880c80970d143e84029a742012c014826d0dba4b52014c04b19560394025874100022a6c1448bc31bae4cfc1c6859304da09149a5922b05ee165c10880110582043c1e58923005102b604280d30a6102a6129829701ba03641c88a78814312ec053409b8f6a12ec3684095800e000a041c09501da025403c804f05da07fc0fa83cf29ce0e7c1d3879b0226199c13d821a80f30254001800701d900ae0cb8cb0804702d40118b3700460004550824101fe3444015846d1a1900ae0118c8500f2064407f809b1a0634441d580011542090401585f9039a343c3998083015a344a041c023039a343c39981c9038e06e43828025072e3314611825f00022a841208a1514221ed4045869d0ae224ec13982570b3a16cc0188d0901ae154c91287510afa14d404180f5118e230c238882d10b60a941d885f506060c04994402b8e0a02843da869d05da0534171873500561f22050c0f30482321468980a11a11026e1e6860501e602a203cc023177e01e43f788c901720eac04d40b98046513436b8d128137344430d83dd2b2250bc687407980462efc00080791542342406a8577042a03fc1d5891a80f3008c59b4025832202e2011c0790046064405c802480f301e4011c0230dae008c04d869d06fd026e12187b1016a0fbc43788cb26f2008c382836706d247e410d824b2672026c1e682ed25e220fc16b402584861ec405a83ef10de232c9bc8023004a02f4382809b0ea6092a05ec08f176902d61be8009004b1a9c6cc4023804600940c880b506fa02e600384c4816b009400087b1016a268c9bc80b90496008c012819125e200043d880b5123a15542a889a302f235b42d688891a61009600087b1016a009400489a307064de2012c0250dbe27ba012c0010f6202d448e89a30aaa34c400087b1016a268ca178ab2804700043d880b5199e008c0128aca804700043d880b5199e0024011891d26f214843eb942f1795009600087b1016a00943eb9346804b02e41be804f00021ec405a8ccf101a02fc01286fb017902fe2049010804b00941c28bb8817b1edc39486130c1a1a6439e82208173013c00087b1016a24742a880b92022061205cc91d0aaa268c69840b595622d4c05a8c3b01720df41c580a7134e335a05ccd35016a013c05c891d1a821f1c17340b5801202d46a080b9aa0234d205ac0b51a8600245a99379123a27542a881ee816b34d4173823f1a6a00241f7886f12e22f42054cd131a220254550800904821e7c23681851a1a02d438b80a90ea227ac39680cd0f8e343a05ac55129ba3542056cd5101534c4c9f340a181ae071204fc00105ed025e00084cc80e70c5c7974061841e06bc36c8c0280b709cc1534051809204ac0f28097098e5572012cc2318624d1a003c06100a2009404a859300b61a8ca7986a7000e3c4c3bc951f05561d1c491820c800f001c0bc8095101a004c485406180a2009410d80950c22016c35184dd2a3e12cc2c981c31022001c354826303220802012c02500e6001c04c8095101a02744a3806100b601441228179000a1a8c54d870b03621e6c13085950b3e4f1c230862b016a02fc9f181b6804b001c04a880d0e16009402d8179153602740288461097605f4351951f24960954176405b800e00140778007048a05e4002942100ed0146002805100b601dc039c007048a05e400280e30362013c0ef83d280b7001c1228179284101460f6800702f2002c122800503b6025440686a325aa01cc02389c7138603aca73831b017a02e421e8061128e02b43cd8045013e01449f188730a02151443a887f252a1aec920861f140a1a0c293805a813f3284290804f194d01ce0398bf7013e029c098409f812a) (q (ReplayFast.packedGroup 6 0x2c01d800f2be9019e937806d00e2056a02fc21b24de01b402e807127421b04141815a80bb19dc12d4059a742020c003404f809e01e202bc45101a501463a980b8808f3224065800501f2516c1f98c910f521b5c64740418fc627a201fcf4905963cb201ac4f9293a00d201ed5a3237a42bc02c403b86b200f417a803f007613447ef8fff0c5a009c20290072a3e0bfc1b582d30d0a03a201fc03d05ea0c245fa403d804e3ef480285b71db2401c1ba83091fa6176401f80412aaa00f4a7f40419db2401c09f82d3185e192c71e84df1ff900fe1848405164100f60138fbd1c7a492c7fe84a3033601a4466864b0e86222a01dc271004e3f7c17a84d1200e18a404b868500461aa41b582fd000616444088262804f00fc60340178d461a1400b90d31d82432200dc9f32379005e35186850d8a0d6c76080fc800300340f68113000600040139199002e3fec0238057218a267c8d080510332002c8cb80410036444403485290685006e028807100ce0dd489a82ed0016010416988df2476206413383231202006c04783da802f009c0f68003022613448d18057218a267c908801706ea44d401d82ec802f009c00181ed0226134490891a32332189c02b90c5133e44440ab8849002e107447988190472209492082ed1c0a0b4ca7c8cbc804f00040f680030226009c89a82ed09a2468cb228ffb218a015c4cf82d311f20c8c01d803d01fe024a01ed64502ee017c7fd80d5232e011437e80bd0a0a25848cd403b8c5202c416982af247623a406e9270804f54a4000c1ed0006044c26891a3218a458c01396451ff60004024800b065249fc40c8825007644d4138813f2222055c16994f900be465a01dd0c52c8a3fec26891a322c60004024800b065249fc40c923b2c8a3fec26891a30a5235c2000d6451ff6458c26891a300ae43144cf91a101662064410923b014600040ab82710a1644d442e81068003045407087e5104a59147fd80c90016000489a803b04090006b228ffb007a09c409f911105a6084ca7c805d232e116c25789770001038642083fb0d6a051c65683a9262a44d2064c8412c8a3fec06482d3027e44d407083fb0e61038627b919a819300f447c913504e24c5406491110752084c0a3805d021a466a051d6451ff602cc40c8825234204548b184d1234643144cf824d06460ca400584f723360fec35a8813195a189489a936b150609c409f84372222055c16980a329f2116c8cb40b3a2c613448d190c51c9e49fc0ab832900e2142c00581a5020e1afc1718116804f07b48b180030226015c862899f2332009c7fd9669226a02cc07d804101c102ce0f68ffb103202cc71840fb84ce0ca4070c051001502ce0f680030226015c003923b0eaa237a013c1ed0006044c26891a32332189c1fc916300ae43144cf91a1049a3aac01e92110166009c89a81511032208440e92410fca1f2c70280fb01c248c493e865701f21cb411c81210d121a1c65e87e911a2175c357881282a34314727837502ad009e0f68113218a458c00184d12346015c4cf91a1004e393c93f8157065201c4005935d009213dc083811523360b4c35a8ca2804f206440e923b0f96009a08ac5d70332465a02bc11500ae059208ac2ad2cd20ae2089cf19000503fe003809e81fb44548648295235d00ee24e803a81f712543b2403b83c200ec20d40e599524e3c64140e39f1a3ca424a8f9881a7034c7958f2709223cba069c31d058e108a01ac059006a06ec24991fa8043065c14e400581ca038c68e87a9026a309407d809f097634542ad8241000a0df41cb8cf70de2034c68b85090316223c0a88ceb28f20082069c0fb026a03940bf80fd25f6156c04f80e31a3a1ea425d8d1501f2064c0fd808501fe034c3a840ff8aa24fbc1a640fd81ca03ec2ad809f0dce038c68e87a9026a12ec68a82410102116c04e92dd19d61b943f78c7d1a3e232407e815527cd001609a80e502fe03ec0718d1d0f52027c25d8d150ab6090408981b318fa020422d800503264b7404288070fde346446483dc81cb038c68e87a9026a03ec04f84bb1a2a156c12080e50102116c96e8ceb0fde31f44648193127615f4403839f000e0d32072c00301c603ec09a818f010a347404f84bb1a2a156c072850902a223243f780d3282d039604f80e3073e04d407d8167285e05e2071c13501c6000c1cd8115190e156c0b6819c81c704d407d8c25013e03fc67b84bb1a2a156c120808108b64b7407387ed1a2e214c36f80e50702562468280e310890456042811502e1067e36b817082f3347c6088d1882a3156c16a819f1a3904562b5815108e503ee04b855b01f61b5c68f8115010a05b4643411581f604d40bc8115034d03ee2ad8d091a3a148c09a8c25010e03ec03d809719ee06dc0428083004906de069855a833f156c120878d033b1b5c68f41138f521c242ad8ceb01022ce40d983370089039604f8b0f033a33440728113175a05b4635419d82262eb40ce8cc5033e06da0cec0e50dae19a429182d511921fbc66380e5033a177a0dbc113175a039425d8cc7199203542af80f90ea1044e0898151013e013c003415182f2013c0d94113822633140a881b10ad633443e38ccd198e3a5c3268c6a836305e44c6827d02ba11ca0d6c569202106760438c088227044c0bc819d034f001c0d9419f8f52) (ReplayFast.packedGroup 6 0xc404e811f1b021dbc599810e8077013c351803b066501160278019051a058450f816e8063001c049823d0102013c3518053023200c2020c04f0d460004a0a821880770a7c18f4029800e0204042800d249600442348bf70172327c11e812d25ba31943f7811910da001462f8ca6803b04d40018011003a12142cf800d0d4e0054925802880630cf4020402988b6001c0498081009e1a8c02380510bbe1fbc4368df900524c940298d6d041e02ea014c04f0d4600c419e8060802f00a400b800c805300ec00b804508c202043538029002a492c008804f006201240bb8d81046a1aa4077826306da0602018c031009e0aac024c0050172010c64f4045802206ba020c41d17f204b45f5403d803224740a0403b802e000a018c04f17ee0a340bb4029802e025200fc3a70f6e009200bc2ed0cf2492c00b89250c7603bc3c0802505d2042c24182250d4e007c014839f06c60602014d24b05da19e400b89250c7603bc3c0819f004b337c1d3401f809e06b46ba83d300fa024200dcae115e22b9400c8402802f0be492582ed002e0e9c1ce87b70051005e00d839f002e031c322401780360e7c176924b004a1bdc4ed86f5002e007c7008180804b006c1cf87b705f2196c368835280370bb4925836706be0a1400b80ef0912060200bd2c3048a05ca00ac11306820f12008c04f0022005417a80170f6e1a7435382ed0036002400380a102321b5c017801d07ae0ce4044401b802a000a00bc0150006004400a8017009e0bd4351868501020024003845b087a1194230801b004a25441ea8065106227a435485d70e2218040b788e10d860a7c3e580310d9e02bc134817f00d6041459982628063013c7dc86a31f9a18a44a886850e92193c24b876f04d100961a78017802a004402782f516c201dc0018011002a00941e883db0e761a2c0c88009013a02642a780b501360494061836d02b50056008804f0d461a1400a86a705da0f5400b805f08b613ec6af843d097611844188307013a02640d581a300ca175c08f8583081a1b0424287092cb6012c047827f0301005e008804f05da1aa434e8017097600c41a2839f074e036c3a683d1035a0f4a018c011002e0bb4354869d068a12ec0cf839d0053036c22e874d0e720f4a00bc6a30022013c00a86a70082008c43b8345033e0e7200ac011009e1a8c99f83490682589c135922b0b2e005424284bb095e12cc2c6802313be056a008c0170022492c25d931525b61d14af28e3d0d4e09c407786eb001a181c00480290106052c0a7828b017e17fca56402983d20e9c1d283c92b260bac0a74017802e492a00dc14f015202fc1c880048023492c00880178976002434b40118022001492584bb001238f402786a7002e30bc15d93788023004492584bb0012005e02786a704e20a3c297880a8023006492584bb2be6492c25d80091c7a013c3538011267e28d2008c6a70032002402786a3008238f400780d70649003e48e80cc801b000c004c04f0d461a140408591005201640078049009a017c008801700120004005951f02ee0864006865f102200f401d849b2352006c3ca802306b61aa41314009802e017c053801100b200240188081191e032c09e806e8063020402c805f0022029c00b800900620e44291805c80631ec41458081012603142af807e802f017c0538017049656dc0024017802e0164042805f001e01240148081009e00c4000800b001a00ec0f0891d000900c600b805f014e00449d0893b0155005e02c800f0092017c04280110062020402786a30d0a005c3128005008a0004005891d1b520784803404580b2017c00b859f1c1a029c0428011189e2edca97808b01c9005e02f80a7043619dc03380112742005c2ca85ef03fa04ac12580ab0089005e02f80a700b202140028017185e05bc66793f3188a05a45db401780be38342c880a7043619dc033865f27420164007804900be2a6c03585d3000a08dc0538011006200a4040813701da2b5c3738bb70002011422580170f62016a033c5e32c5a060a02fc59100ce197c9d08059001e0124026821b00be019c034800506fa24749bc8551049614046b687b9105501a63db83e30d821c740f14067843619dc9d0805900ce01a43db83e30b961f840a686c10dae0efa034c06700be00141be891d0aa24e8402f800500b2086c0d1837d001e0134024937904961404245850f04ca20aa033c21b0cee0f8c25c405f809e0164007804d0d4601a40248a1b113600a44508159043619dc9d080a50d4e1aa414e8067088a112c02f84b70d8201b40eb853f0a7206d492f82db0b1221540b5827707f901b69d0804f00b2003c02686a300d2086c25b86c102b219dc0098591014a15b40ec8335079605d41f8839e80cf013c02c800f009a1a8c03486a7053a00a4354804914362284350821b06fa57cc011829500ea019c33b93a103560df402c804f0d460f8c2e58101025e0ca46694069a742086c25986c100b2003c00986a90506078c4ed815a80cf0d140ca405f809e1a8c084400f8d4e003a02ec16f02c201ec20e400f80be0044937821b00ba03dc03687f32742019c141843700d206bc00886a300521efc040804f001d01a6937806d27421fcc10d80f700ba019c1418437262a017c05380110d4600a43df80710b2203ac040804f05b2040c007c0011246)))) (q (q (ReplayFast.packedGroup 5 0x12ec61e95dd01f21ec402185510dd202042398160801f1a8c000800706fa003402781590d420044040800908b6003c3b78171073e05bc6b684ef113e0574079872f0a3900460cf800d0d46013c11386850d4e0a7400587bf004200cc068800106fa0e7c0c78195032200f4008804f0d46003434e81590d4e000419783670c7a4e02005c52f0001001e006804f0d46002c44d8001068a002c35386a3001a0624000955b003e013c0158007054200640148027031e005a015c461001100a6000833f004f002c35386a3001a0624000804f1136556c00f80270012001c150801906fa1b5c18280290106005e27c8017206100a64d18ae0804f002c35386a3001a0624000804f1136556c00f85b90e121a1421e8461000e00dc15080190b02239c411920f09f205ea00fc04f0d4608b200acc930976327a005c005095a0002001c345140e063c00f40018002000a003c04f0d46038a000c6a9001211942308081001a013c351800100160054a8f81491136001c3888071030e02340b7829f1141005600484bb0102013c38180148017000417682dd026a001e000869d0d5200242328461000e0204006804f0d46547c01586df005d0006004809d05da119423080070102003402786a3005205f4000811901ea009ca8f8149113600ac388816f053e228496a800b26b1009e00484bb000e02040278015189e2edc005c3cb06ed0006004802902fa0bb42328461000e020400682b7056a0b7416f83b5016a10dc9a5813b001600ac62780008017002422d86d702e200e40af40018012027425d843d08b611940038081001a1a8c000804900161b3499e832307b648ac3a486a30d9a013c3428027005a102c528887913921f2c1ad80fd0c4e1062015c04f0d46547c0a4889b0e2205bc0b18299002100a60038db8802b0bd402440119fae3f742468fd4801b005425d80110019005eadb81408023005c36f8011002a12ec00b84af00520df41ce8083012600ac4698c6d19261944642402b802e005425d8011095e00a41ce808301ce0df401580930d0a2fcc00280cb027a157c36b8087023900ae04988e50ea63282014c37d073212fc6584017802a0df425d80110056005425d8011002e04c45fb40178022005425d8083012600a4353837d0012013c00b93390196323c09e80870bfe3cb2014c015097600446498af90052020c0a1402986fa57d200ec04f0d461dfa00bc0192bd1005600a8345002d0056006832b0006003400e843d0d4e005c1918015249600442348081000e00a4049804100620114023855f0075011e008800d003a00543538029000e005c191843d0102026402084692496) (q (ReplayFast.packedGroup 4 0x3402786a305da005c0398e6905ba01549788a0702964d9c093401785da000c007800b0d4e013c351801705420a4c16583d505ba3f6a00bc00b001e0bb4353804f0d46005c03282dd2ba5005e027800b0066003c00886a70d461efc20588790f96000400686850032015491e92f1002d006600082ed0cf2002c353800d0d0a0b7406f8a4b031e189c00bc139140d000e027800b0066003c00886a70d461efc000800d0d0a005c79f8f431e96102c313887906d61f2c187841905da1d2433c81711a72000a00bc04f0066001435386a30f7e00041be800d0d0a006400b8f831efe3c8c7c28295050249f47a7856511d249041f68e0510ce0dd441d8f5d1d7a054a00cc6a7009e1a8c18782d106ea39a200bcdb310f21f2c00b829510fe1f9c43a924124760014353800106fa003402786a3003201cc7348f931afa15941f6886706ea20ec7b288df1d7a02da00cc00d0d0a13b493e8f6106ea3d4200bc6a7001a013c35186851f3e3e4401f927c80231a9c35187bf000e00340278685087a00240198435039e0d841658011002e3e0c7c881a10e49005e003804f0d4e10f400484350d460d84165806300020a1c2ff8cf90732329a008c44d08a2021c19691cc801f0004353804f001e00440048083185e058421a401181b20004002837d009e) (ReplayFast.packedGroup 3 0xbb4027800d0d46003c353800b00060b0c0048099013a00040d181ab02b21dbc1ed817107a605740c2818d073d000e17680030012026404e8001034606ac0d4804f000a05740c2827f01820b8c0b883d314c20e7a002c001000606ac0048a0707a21d6c04781228007002c007801100020014353837d009e1a140018017003204a400a80b908ce03e420b891d27161ec42a8886f0dd211cc46588a5010a513409984a9019e08c200cc00b001e1a9c3518e6906ea002c0278001001a015497886a70d46002c0078e69009e01cc00b800300020df409480b90976119c19780ad028a138407840178016003c00880010d4e))) (q (ReplayFast.packedGroup 2 0x1a8c00382c30035001e0018134800b13e400386a7001a013c35180570069000e1768003009e001400483db09f206c2004c0050cf2000c2e78001001a013c35186d70ede0dfc1cf81b106ce0da408d837b07a1001600180010016001c353800901061fcc2798a0709f2211400985f7024e30cc00e824a8007) (q (ReplayFast.packedGroup 1 0x1edc37d86d705da19e400485cf000e0014229853302220f4a002c0050045002635382ed0002000c1d387b70cf2009439586d71abe002c1be800d009e) (ReplayFast.packedGroup 0 0x4f8003068a0002001c0030d4e00046af83a7073a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38110 : (runProg 6 (evenMask 217) (s38110,get4 s38110 0) p38110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h12 h48 h84 h86 h88 h94 h96 h102 h104 h106 h108 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,(R Z6977 u108 108),(R u1 Z3 1)⟩,⟨(R u94 Z713 94),(R Z4472 u96 96),(R Z7843 u108 108),(R u94 Z713 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5206 u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,Z6154,Z2668,Z2668⟩⟩,⟨⟨Z141,Z3642,Z7129,Z141⟩,⟨Z941,(R (R Z4768 u84 84) u86 86),Z941,Z941⟩,⟨(R Z1918 u102 102),(R Z5350 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2850 127),Z6336,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3854,Z7288,(R u15 Z320 15)⟩,⟨Z1241,(R (R Z4947 u12 12) u86 86),Z1241,Z1241⟩,⟨(R (R u106 Z2184 106) u108 108),Z5641,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3061 127),Z6660,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4172,Z7601,(R u106 Z503 106)⟩,⟨Z1396,(R (R Z5062 u84 84) u96 96),Z1396,Z1396⟩,⟨(R u49 Z2509 49),Z5970,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R Z6843 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3495,Z7010,(R u65 Z26 65)⟩,⟨(R u79 Z746 79),(R Z4530 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1787,(R (R Z5249 u84 84) u102 102),Z1787,Z1787⟩,⟨(R Z2698 u84 84),Z6198,(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z188 u84 84),Z3683,Z7179,(R Z188 u84 84)⟩,⟨Z986,(R Z4849 u96 96),Z986,Z986⟩,⟨(R Z1948 u40 40),(R (R Z5384 u86 86) u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u88 Z2898 88),Z6436,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3884,Z7359,(R (R Z378 u24 24) u40 40)⟩,⟨Z1287,(R Z4979 u12 12),Z1287,Z1287⟩,⟨(R u48 Z2248 48),(R Z5726 u96 96),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u122 Z3108 122),Z6719,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨Z594,(R Z4260 u86 86),Z7649,Z594⟩,⟨(R Z1443 u96 96),(R Z5083 u86 86),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2531 113),Z6014,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),Z6884,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3553,Z7040,(R u1 Z43 1)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4600 u102 102),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1821,(R (R Z5280 u84 84) u102 102),Z1821,Z1821⟩,⟨Z2750,Z6242,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),Z3756,Z7219,(R u65 Z232 65)⟩,⟨(R Z1074 u86 86),Z4897,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2075 104),Z5519,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u113 Z2953 113),Z6482,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4062 u12 12),Z7444,(R u1 Z414 1)⟩,⟨(R u94 Z1325 94),(R (R Z5009 u12 12) u96 96),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2338,Z5782,Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z6755,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4310 u86 86),(R Z7736 u108 108),(R u15 Z631 15)⟩,⟨Z1490,(R (R Z5139 u96 96) u102 102),Z1490,Z1490⟩,⟨(R u113 Z2568 113),Z6062,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,Z6908,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3595,Z7095,(R u1 Z92 1)⟩,⟨Z885,Z4732,Z885,Z885⟩,⟨(R u104 Z1857 104),(R Z5315 u86 86),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2801 u86 86),Z6286,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z272,Z3795,Z7255,Z272⟩,⟨(R u88 Z1159 88),(R (R (R Z4926 u12 12) u84 84) u96 96),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2110 106),Z5560,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u122 (R u106 Z3008 106) 122),Z6572,(R u122 (R u106 Z3008 106) 122),(R u122 (R u106 Z3008 106) 122)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4114 u12 12),Z7486,(R Z480 u12 12)⟩,⟨Z1370,(R Z5030 u12 12),Z1370,Z1370⟩,⟨(R u48 Z2364 48),Z5855,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u94 Z3213 94),Z6785,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z689,Z4390,Z7774,Z689⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5178,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z6108,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3375,Z6936,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3455,Z6992,(R u1 Z9 1)⟩,⟨(R u94 Z717 94),Z4492,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R Z1734 u42 42),(R (R Z5224 u84 84) u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2672,Z6162,Z2672,Z2672⟩⟩,⟨⟨(R Z162 u12 12),Z3649,Z7142,(R Z162 u12 12)⟩,⟨(R Z965 u84 84),(R (R Z4775 u84 84) u102 102),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1923,(R (R Z5365 u86 86) u96 96),Z1923,Z1923⟩,⟨Z2870,Z6402,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z335 79),Z3864,Z7305,(R u79 Z335 79)⟩,⟨Z1251,(R Z4960 u12 12),Z1251,Z1251⟩,⟨Z2198,(R (R Z5708 u96 96) u102 102),Z2198,Z2198⟩,⟨Z3071,(R Z6676 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4190 u84 84) u86 86),Z7619,(R u15 Z524 15)⟩,⟨Z1403,(R Z5068 u84 84),Z1403,Z1403⟩,⟨(R u49 Z2515 49),Z5982,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),Z6853,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,Z7014,(R u65 Z30 65)⟩,⟨(R u79 Z750 79),(R Z4544 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,(R (R Z5263 u84 84) u96 96),Z1796,Z1796⟩,⟨(R u49 Z2707 49),Z6210,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3697,Z7185,(R Z192 u84 84)⟩,⟨Z1023,(R Z4857 u96 96),Z1023,Z1023⟩,⟨(R (R Z1999 u40 40) u47 47),(R (R Z5389 u86 86) u102 102),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6444,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z3982 u84 84),(R Z7390 u108 108),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1296,(R Z4983 u12 12),Z1296,Z1296⟩,⟨Z2300,(R Z5746 u96 96),Z2300,Z2300⟩,⟨(R Z3122 u108 108),(R Z6726 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z605,(R (R Z4270 u86 86) u96 96),Z7658,Z605⟩,⟨Z1447,(R Z5093 u102 102),Z1447,Z1447⟩,⟨(R u113 Z2535 113),Z6022,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6889,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3563,Z7047,(R u65 Z63 65)⟩,⟨(R u79 Z789 79),(R Z4616 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1828,(R Z5290 u84 84),Z1828,Z1828⟩,⟨Z2768,Z6254,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3761,Z7230,(R u65 Z239 65)⟩,⟨Z1086,(R (R Z4910 u12 12) u96 96),Z1086,Z1086⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5534 u96 96),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u122 Z2992 122),Z6536,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z429,(R Z4074 u12 12),Z7451,Z429⟩,⟨(R u122 Z1329 122),(R Z5013 u12 12),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2343,(R Z5795 u102 102),Z2343,Z2343⟩,⟨Z3177,Z6761,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4326 u96 96),(R Z7743 u108 108),(R u79 Z646 79)⟩,⟨(R u94 Z1532 94),(R Z5148 u102 102),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u122 (R u113 Z2572 113) 122),Z6072,(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3325,Z6913,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,Z7103,(R u1 Z104 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4738 u12 12),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1871,(R Z5328 u86 86),Z1871,Z1871⟩,⟨(R (R Z2805 u86 86) u102 102),Z6302,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3810,Z7262,(R Z295 u102 102)⟩,⟨Z1181,(R (R Z4931 u12 12) u84 84),Z1181,Z1181⟩,⟨(R u106 Z2116 106),Z5576,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u122 Z3013 122),Z6590,(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4124 u84 84),Z7572,(R Z484 u42 42)⟩,⟨Z1377,(R Z5044 u12 12),Z1377,Z1377⟩,⟨Z2384,Z5886,Z2384,Z2384⟩,⟨(R u94 Z3219 94),Z6808,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R Z695 u30 30),Z4414,Z7792,(R Z695 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5192,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),Z6120,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,(R Z6941 u108 108),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,Z6997,(R u1 Z18 1)⟩,⟨(R u15 Z728 15),(R Z4513 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1752 106),(R Z5233 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2681,Z6174,Z2681,Z2681⟩⟩,⟨⟨(R Z166 u12 12),Z3666,(R Z7163 u108 108),(R Z166 u12 12)⟩,⟨Z972,(R (R Z4790 u86 86) u102 102),Z972,Z972⟩,⟨Z1932,(R (R Z5372 u86 86) u96 96),Z1932,Z1932⟩,⟨(R (R Z2883 u24 24) u40 40),Z6412,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z344 79),Z3874,Z7333,(R u79 Z344 79)⟩,⟨Z1260,(R Z4969 u12 12),Z1260,Z1260⟩,⟨Z2230,(R Z5715 u96 96),Z2230,Z2230⟩,⟨Z3091,(R Z6684 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4218 u84 84) u102 102),Z7627,(R u79 Z544 79)⟩,⟨Z1412,(R Z5074 u86 86),Z1412,Z1412⟩,⟨(R u49 Z2522 49),Z5994,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3257 127),Z6860,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z35,Z3519,(R Z7027 u108 108),Z35⟩,⟨(R u79 Z754 79),(R Z4556 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,(R Z5269 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2731 113),Z6218,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3704,Z7193,(R u1 Z200 1)⟩,⟨Z1048,Z4867,Z1048,Z1048⟩,⟨(R u104 Z2006 104),(R Z5411 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2929 49),Z6458,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4008 u96 96),Z7415,(R u104 (R u88 Z395 88) 104)⟩,⟨(R u94 Z1315 94),(R Z4992 u12 12),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2317 u47 47),(R Z5756 u102 102),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3136 63),Z6736,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4278 u86 86) u102 102),Z7665,(R Z614 u108 108)⟩,⟨(R Z1470 u30 30),(R Z5106 u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2540 113),Z6034,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6896 u108 108),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,Z7055,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4684,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1838,(R Z5302 u84 84),Z1838,Z1838⟩,⟨Z2775,Z6270,Z2775,Z2775⟩⟩,⟨⟨Z260,Z3765,Z7235,Z260⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4916 u12 12),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2095,(R Z5541 u96 96),Z2095,Z2095⟩,⟨(R u122 Z2998 122),Z6548,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4081 u12 12),Z7462,(R u65 Z441 65)⟩,⟨(R u122 (R u94 Z1333 94) 122),(R Z5019 u12 12),(R u122 (R u94 Z1333 94) 122),(R u122 (R u94 Z1333 94) 122)⟩,⟨Z2348,(R Z5809 u102 102),Z2348,Z2348⟩,⟨(R Z3201 u30 30),Z6771,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z657 79),Z4346,Z7757,(R u79 Z657 79)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z5156,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6084 u108 108),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3347,Z6919,Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,Z7109,(R u65 Z117 65)⟩,⟨(R Z915 u86 86),(R Z4746 u12 12),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1879,(R Z5334 u86 86),Z1879,Z1879⟩,⟨(R u63 Z2826 63),Z6314,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3823,Z7268,(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4936 u12 12) u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2169 106),Z5586,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u63 Z3025 63),Z6608,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4140,Z7589,(R u106 Z489 106)⟩,⟨Z1387,(R Z5049 u12 12),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5934 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3223 94),Z6821,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u94 Z703 94),Z4424,(R Z7808 u108 108),(R u94 Z703 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5196 u84 84) u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2645,Z6132,Z2645,Z2645⟩,⟨Z3397,Z6961,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z7004 u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z742 79),(R (R Z4518 u96 96) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,(R Z5237 u84 84),Z1770,Z1770⟩,⟨Z2690,Z6186,Z2690,Z2690⟩⟩,⟨⟨Z176,Z3672,Z7170,Z176⟩,⟨Z979,(R Z4815 u96 96),Z979,Z979⟩,⟨Z1942,(R Z5379 u86 86),Z1942,Z1942⟩,⟨(R u104 Z2891 104),Z6428,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z374 u24 24),Z3879,Z7339,(R Z374 u24 24)⟩,⟨Z1282,(R Z4974 u12 12),Z1282,Z1282⟩,⟨(R Z2238 u108 108),(R (R Z5720 u96 96) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3096,Z6704,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z556 79),(R Z4246 u84 84),Z7644,(R u79 Z556 79)⟩,⟨Z1430,(R Z5078 u86 86),Z1430,Z1430⟩,⟨(R u113 Z2527 113),Z6006,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R Z6876 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3533,Z7032,(R u1 Z39 1)⟩,⟨(R u15 Z760 15),Z4584,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,(R Z5275 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2739 113),Z6226,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3730,Z7199,(R u65 Z221 65)⟩,⟨Z1065,(R Z4875 u102 102),Z1065,Z1065⟩,⟨Z2029,(R Z5475 u102 102),Z2029,Z2029⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6472,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4048,(R Z7429 u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u122 (R u94 Z1321 94) 122),(R (R (R Z5003 u12 12) u96 96) u102 102),(R u122 (R u94 Z1321 94) 122),(R u122 (R u94 Z1321 94) 122)⟩,⟨Z2328,Z5774,Z2328,Z2328⟩,⟨(R u127 Z3153 127),Z6748,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R Z4294 u86 86),Z7682,Z618⟩,⟨(R u94 Z1480 94),Z5117,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2545 49),Z6050,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R (R Z3316 u96 96) u112 112),Z6902,(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3585,Z7069,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4704,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1850 104),(R Z5311 u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2779,Z6278,Z2779,Z2779⟩⟩,⟨⟨Z267,Z3773,Z7251,Z267⟩,⟨(R Z1153 u24 24),(R (R (R Z4921 u12 12) u84 84) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2104 u42 42),(R Z5553 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u122 Z3004 122),Z6560,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4092 u12 12),Z7466,(R u65 Z450 65)⟩,⟨Z1363,(R (R Z5024 u12 12) u102 102),Z1363,Z1363⟩,⟨Z2356,Z5825,Z2356,Z2356⟩,⟨(R u122 Z3209 122),Z6777,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨Z669,(R Z4378 u96 96),Z7763,Z669⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5162 u102 102),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2598 49),Z6096,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3355,(R Z6927 u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,Z7114,(R u65 Z128 65)⟩,⟨Z934,(R Z4757 u96 96),Z934,Z934⟩,⟨Z1896,(R Z5340 u86 86),Z1896,Z1896⟩,⟨(R u127 Z2841 127),Z6328,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3829,(R Z7283 u108 108),(R u15 Z309 15)⟩,⟨Z1235,(R (R Z4942 u12 12) u86 86),Z1235,Z1235⟩,⟨(R u122 (R u106 Z2179 106) 122),(R Z5606 u96 96),(R u122 (R u106 Z2179 106) 122),(R u122 (R u106 Z2179 106) 122)⟩,⟨(R u127 Z3050 127),Z6620,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4153 u102 102),Z7594,(R u106 Z498 106)⟩,⟨Z1392,(R Z5056 u12 12),Z1392,Z1392⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z5962,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨(R u63 Z3238 63),Z6826,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z708,Z4452,Z7813,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5200 u84 84) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,Z6140,Z2664,Z2664⟩,⟨Z3413,Z6968,Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3445,Z6978,(R u1 Z4 1)⟩,⟨(R u94 Z714 94),(R Z4480 u102 102),(R Z7844 u108 108),(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5207 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,Z6156,Z2669,Z2669⟩⟩,⟨⟨Z147,Z3644,Z7133,Z147⟩,⟨Z960,(R Z4771 u84 84),Z960,Z960⟩,⟨(R Z1919 u102 102),(R (R Z5354 u86 86) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2852 127),Z6338,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3858,Z7290,(R u79 Z328 79)⟩,⟨Z1242,(R (R Z4949 u12 12) u86 86),Z1242,Z1242⟩,⟨Z2189,(R Z5653 u96 96),Z2189,Z2189⟩,⟨(R u127 Z3062 127),Z6664,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4178,Z7606,(R u106 Z504 106)⟩,⟨Z1398,(R Z5063 u84 84),Z1398,Z1398⟩,⟨(R u49 Z2510 49),Z5972,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),Z6845,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3496,(R Z7011 u108 108),(R u65 Z27 65)⟩,⟨(R u79 Z747 79),(R Z4532 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,(R (R Z5258 u84 84) u96 96),Z1788,Z1788⟩,⟨(R Z2699 u84 84),Z6200,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z189,Z3684,Z7180,Z189⟩,⟨Z990,(R (R Z4850 u96 96) u102 102),Z990,Z990⟩,⟨Z1977,(R (R Z5385 u86 86) u102 102),Z1977,Z1977⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6438,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3885,Z7360,(R (R Z379 u24 24) u40 40)⟩,⟨Z1288,(R (R Z4980 u12 12) u96 96),Z1288,Z1288⟩,⟨(R u48 Z2259 48),(R Z5738 u96 96),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u122 Z3110 122),Z6721,(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨Z599,(R Z4262 u86 86),Z7650,Z599⟩,⟨(R Z1444 u84 84),(R Z5085 u86 86),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2532 113),Z6016,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6885,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3555,Z7041,(R u1 Z44 1)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4604 u102 102),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1822,(R (R Z5283 u84 84) u102 102),Z1822,Z1822⟩,⟨Z2753,Z6244,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z233 65),Z3758,Z7221,(R u65 Z233 65)⟩,⟨Z1075,(R (R Z4904 u12 12) u84 84),Z1075,Z1075⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z5530,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u113 Z2955 113),Z6484,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4064 u12 12),Z7445,(R u1 Z415 1)⟩,⟨(R u94 Z1326 94),(R (R Z5010 u12 12) u96 96),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2339,Z5788,Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z6756,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4314,Z7738,(R u15 Z634 15)⟩,⟨Z1492,(R Z5142 u96 96),Z1492,Z1492⟩,⟨(R u122 (R u113 Z2569 113) 122),Z6064,(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3321,Z6909,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3596,Z7097,(R u1 Z101 1)⟩,⟨Z887,(R (R Z4734 u12 12) u84 84),Z887,Z887⟩,⟨Z1860,(R (R Z5316 u86 86) u96 96),Z1860,Z1860⟩,⟨(R (R Z2802 u86 86) u102 102),Z6288,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z275,Z3797,Z7257,Z275⟩,⟨(R u88 Z1161 88),(R (R Z4927 u12 12) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2112 106),Z5564,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u122 Z3009 122),Z6580,(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4116 u12 12),Z7568,(R (R Z481 u12 12) u42 42)⟩,⟨Z1371,(R Z5034 u12 12),Z1371,Z1371⟩,⟨Z2368,Z5856,Z2368,Z2368⟩,⟨(R u122 (R u94 Z3216 94) 122),Z6790,(R u122 (R u94 Z3216 94) 122),(R u122 (R u94 Z3216 94) 122)⟩⟩,⟨⟨(R Z692 u30 30),Z4400,(R Z7788 u108 108),(R Z692 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5181,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),Z6110,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3376,Z6937,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3456,Z6993,(R u1 Z10 1)⟩,⟨Z719,Z4506,Z719,Z719⟩,⟨Z1735,(R Z5225 u84 84),Z1735,Z1735⟩,⟨Z2673,Z6164,Z2673,Z2673⟩⟩,⟨⟨(R Z163 u12 12),Z3651,Z7148,(R Z163 u12 12)⟩,⟨(R Z966 u84 84),(R Z4782 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1929,(R (R Z5367 u86 86) u96 96),Z1929,Z1929⟩,⟨(R Z2880 u40 40),Z6404,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,Z7322,(R u79 Z340 79)⟩,⟨Z1254,(R Z4964 u12 12),Z1254,Z1254⟩,⟨Z2204,(R Z5709 u96 96),Z2204,Z2204⟩,⟨Z3079,(R Z6678 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4210 u84 84) u96 96),Z7621,(R u15 Z531 15)⟩,⟨Z1405,(R Z5071 u84 84),Z1405,Z1405⟩,⟨(R u49 Z2516 49),Z5984,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3254 127),Z6854,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,Z7023,(R u65 Z31 65)⟩,⟨(R u79 Z751 79),(R Z4546 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1799,(R (R Z5266 u84 84) u96 96),Z1799,Z1799⟩,⟨(R u49 Z2717 49),Z6212,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3699,Z7186,(R Z193 u84 84)⟩,⟨Z1025,(R Z4859 u102 102),Z1025,Z1025⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5391 u86 86),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2912,Z6453,Z2912,Z2912⟩⟩,⟨⟨(R u88 Z391 88),(R Z3986 u86 86),Z7392,(R u88 Z391 88)⟩,⟨Z1302,(R Z4986 u12 12),Z1302,Z1302⟩,⟨Z2304,(R Z5751 u96 96),Z2304,Z2304⟩,⟨Z3124,Z6727,Z3124,Z3124⟩⟩,⟨⟨Z608,(R (R Z4272 u86 86) u96 96),(R Z7662 u108 108),Z608⟩,⟨Z1464,Z5102,Z1464,Z1464⟩,⟨(R u113 Z2536 113),Z6024,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),Z6891,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R Z7048 u108 108),(R u65 Z64 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4620 u102 102),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1832,(R Z5291 u84 84),Z1832,Z1832⟩,⟨Z2769,Z6256,Z2769,Z2769⟩⟩,⟨⟨Z244,Z3762,Z7232,Z244⟩,⟨Z1095,(R Z4911 u12 12),Z1095,Z1095⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z5536 u96 96),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u122 (R u106 Z2994 106) 122),Z6538,(R u122 (R u106 Z2994 106) 122),(R u122 (R u106 Z2994 106) 122)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4076 u12 12),Z7453,(R u65 Z434 65)⟩,⟨(R u122 Z1330 122),(R Z5015 u12 12),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2344,(R Z5802 u102 102),Z2344,Z2344⟩,⟨(R Z3198 u58 58),Z6762,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4328 u96 96),Z7744,(R u79 Z647 79)⟩,⟨(R u94 Z1533 94),Z5151,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u113 Z2573 113),Z6078,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3326,Z6914,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z113,Z3616,Z7104,Z113⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4740 u12 12) u96 96),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1873,(R (R Z5329 u86 86) u96 96),Z1873,Z1873⟩,⟨Z2806,Z6304,Z2806,Z2806⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3813,Z7263,(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 Z1218 88),(R (R Z4932 u12 12) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2135,Z5579,Z2135,Z2135⟩,⟨Z3018,Z6592,Z3018,Z3018⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4126 u86 86),(R Z7573 u108 108),(R (R Z485 u12 12) u42 42)⟩,⟨Z1381,(R Z5045 u12 12),Z1381,Z1381⟩,⟨(R u106 Z2393 106),Z5890,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u122 Z3220 122),Z6814,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R Z696 u30 30),Z4416,Z7794,(R Z696 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5193 u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6122,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,Z6942,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z6998,(R u65 Z19 65)⟩,⟨(R u15 Z731 15),(R Z4514 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u106 Z1753 106),(R Z5234 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2684,Z6176,Z2684,Z2684⟩⟩,⟨⟨(R Z167 u12 12),Z3668,(R Z7165 u108 108),(R Z167 u12 12)⟩,⟨Z973,(R Z4793 u86 86),Z973,Z973⟩,⟨Z1933,(R (R Z5373 u86 86) u102 102),Z1933,Z1933⟩,⟨(R (R Z2884 u24 24) u40 40),Z6414,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3875,Z7334,(R u79 Z346 79)⟩,⟨Z1262,(R (R Z4970 u12 12) u102 102),Z1262,Z1262⟩,⟨Z2235,(R Z5716 u96 96),Z2235,Z2235⟩,⟨(R Z3092 u58 58),Z6692,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4230 u84 84),Z7628,(R u79 Z545 79)⟩,⟨(R Z1415 u12 12),(R Z5075 u86 86),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u49 Z2524 49),Z5996,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),Z6861,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,(R Z7028 u108 108),(R u1 Z36 1)⟩,⟨(R u79 Z755 79),Z4565,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1812,(R Z5271 u84 84),Z1812,Z1812⟩,⟨(R u113 Z2732 113),Z6220,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3706,Z7194,(R u1 Z201 1)⟩,⟨Z1049,(R Z4870 u102 102),Z1049,Z1049⟩,⟨(R u104 Z2007 104),(R Z5417 u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2930 49),Z6460,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4014 u102 102),Z7417,(R u88 Z396 88)⟩,⟨Z1317,(R (R Z4993 u12 12) u102 102),Z1317,Z1317⟩,⟨(R Z2318 u47 47),(R Z5759 u102 102),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3140 63),Z6738,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4280 u86 86) u102 102),(R Z7678 u108 108),(R Z615 u108 108)⟩,⟨(R Z1471 u30 30),Z5109,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2541,Z6036,Z2541,Z2541⟩,⟨(R u127 Z3291 127),Z6898,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,Z7056,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4688,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1845 104),(R Z5305 u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2776,Z6272,Z2776,Z2776⟩⟩,⟨⟨Z261,Z3767,Z7236,Z261⟩,⟨Z1129,(R Z4918 u12 12),Z1129,Z1129⟩,⟨Z2096,Z5545,Z2096,Z2096⟩,⟨(R u122 (R u106 Z3001 106) 122),(R Z6552 u108 108),(R u122 (R u106 Z3001 106) 122),(R u122 (R u106 Z3001 106) 122)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4082 u12 12),(R Z7463 u108 108),(R u65 Z446 65)⟩,⟨(R u122 Z1334 122),(R Z5020 u12 12),(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨(R u48 Z2350 48),(R Z5810 u102 102),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3202 u30 30) u58 58),(R Z6774 u108 108),(R (R Z3202 u30 30) u58 58),(R (R Z3202 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z658 79),Z4350,(R Z7759 u108 108),(R u79 Z658 79)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5157 u102 102),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2577 113),Z6088,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3351,Z6920,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,Z7110,(R u65 Z118 65)⟩,⟨Z917,(R Z4749 u12 12),Z917,Z917⟩,⟨Z1885,(R Z5335 u86 86),Z1885,Z1885⟩,⟨(R u127 Z2834 127),Z6316,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z3826,Z7269,Z300⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4938 u12 12) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u122 (R u106 Z2170 106) 122),(R Z5589 u102 102),(R u122 (R u106 Z2170 106) 122),(R u122 (R u106 Z2170 106) 122)⟩,⟨(R u63 Z3037 63),(R Z6610 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4144,Z7591,(R u106 Z492 106)⟩,⟨Z1388,(R Z5050 u12 12),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5956,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),Z6823,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z704,(R Z4426 u96 96),(R Z7809 u108 108),Z704⟩,⟨Z1659,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1659,Z1659⟩,⟨Z2647,Z6134,Z2647,Z2647⟩,⟨Z3399,Z6962,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z7005,(R u65 Z23 65)⟩,⟨(R u79 Z743 79),(R (R Z4520 u96 96) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1774,(R (R Z5238 u84 84) u102 102),Z1774,Z1774⟩,⟨(R Z2695 u84 84),Z6188,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z178,Z3675,Z7173,Z178⟩,⟨Z980,Z4824,Z980,Z980⟩,⟨Z1943,(R Z5380 u86 86),Z1943,Z1943⟩,⟨(R u88 Z2892 88),(R Z6430 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z375 u40 40),Z3880,Z7340,(R Z375 u40 40)⟩,⟨Z1283,(R Z4976 u12 12),Z1283,Z1283⟩,⟨(R Z2240 u108 108),(R (R Z5722 u96 96) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 Z3099 122),Z6714,(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4250 u84 84),Z7646,(R u79 Z557 79)⟩,⟨Z1436,(R (R Z5079 u86 86) u102 102),Z1436,Z1436⟩,⟨(R u113 Z2528 113),Z6008,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3262 127),Z6878,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z7034,(R u1 Z40 1)⟩,⟨(R u15 Z761 15),Z4588,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R Z5276 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z6228,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,Z7215,(R u65 Z225 65)⟩,⟨(R Z1070 u86 86),Z4877,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2062 104),Z5487,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z6474 u108 108),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z406,(R Z4052 u12 12),Z7430,Z406⟩,⟨Z1322,(R (R Z5004 u12 12) u96 96),Z1322,Z1322⟩,⟨Z2329,Z5777,Z2329,Z2329⟩,⟨(R u127 Z3154 127),Z6749,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4302 u86 86),Z7683,(R u15 Z621 15)⟩,⟨(R u94 Z1481 94),(R Z5118 u102 102),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2547 49),Z6052,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,Z6904,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3589,Z7070,Z87⟩,⟨(R u113 (R u65 Z857 65) 113),Z4708,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1851 104),(R Z5312 u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2781,Z6280,Z2781,Z2781⟩⟩,⟨⟨Z268,Z3774,(R Z7252 u108 108),Z268⟩,⟨(R Z1154 u24 24),(R (R Z4922 u12 12) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2105 u42 42),(R Z5554 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u122 (R u106 Z3005 106) 122),Z6562,(R u122 (R u106 Z3005 106) 122),(R u122 (R u106 Z3005 106) 122)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4098 u12 12),Z7477,(R u65 Z452 65)⟩,⟨Z1364,(R (R Z5026 u12 12) u102 102),Z1364,Z1364⟩,⟨Z2358,Z5826,Z2358,Z2358⟩,⟨(R u122 (R u94 Z3210 94) 122),Z6781,(R u122 (R u94 Z3210 94) 122),(R u122 (R u94 Z3210 94) 122)⟩⟩,⟨⟨Z671,(R Z4380 u96 96),Z7764,Z671⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5163 u102 102),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u49 Z2609 49),Z6102,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3357,Z6929,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,Z7115,(R u65 Z129 65)⟩,⟨Z936,Z4758,Z936,Z936⟩,⟨Z1911,(R (R Z5341 u86 86) u96 96),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z6330 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3830,(R Z7284 u108 108),(R u15 Z315 15)⟩,⟨Z1236,(R (R (R Z4943 u12 12) u86 86) u102 102),Z1236,Z1236⟩,⟨(R u106 Z2180 106),(R Z5607 u96 96),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u127 Z3051 127),Z6624,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z499,(R Z4154 u102 102),Z7595,Z499⟩,⟨Z1393,(R (R Z5057 u84 84) u86 86),Z1393,Z1393⟩,⟨(R u48 (R Z2477 u47 47) 48),Z5964,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3240 63),Z6827,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u94 Z709 94),Z4464,Z7815,(R u94 Z709 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5202 u84 84) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,Z6148,Z2665,Z2665⟩,⟨Z3415,Z6972,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3451,Z6979,(R u1 Z5 1)⟩,⟨Z715,Z4482,(R Z7846 u108 108),Z715⟩,⟨Z1712,(R Z5212 u84 84),Z1712,Z1712⟩,⟨Z2670,Z6158,Z2670,Z2670⟩⟩,⟨⟨Z153,Z3645,Z7134,Z153⟩,⟨Z961,(R (R Z4773 u84 84) u96 96),Z961,Z961⟩,⟨(R Z1920 u102 102),(R (R Z5363 u86 86) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2859,Z6340,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3860,Z7299,(R u79 Z331 79)⟩,⟨Z1247,(R (R Z4950 u12 12) u86 86),Z1247,Z1247⟩,⟨Z2191,(R (R Z5654 u96 96) u102 102),Z2191,Z2191⟩,⟨(R u127 Z3063 127),Z6668,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z506,Z4184,Z7608,Z506⟩,⟨Z1399,(R (R Z5064 u84 84) u102 102),Z1399,Z1399⟩,⟨(R u49 Z2511 49),Z5978,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),Z6846,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3498,Z7012,(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R Z4536 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,(R (R (R Z5259 u84 84) u96 96) u102 102),Z1789,Z1789⟩,⟨Z2700,Z6202,Z2700,Z2700⟩⟩,⟨⟨(R Z190 u84 84),Z3686,(R Z7183 u108 108),(R Z190 u84 84)⟩,⟨(R Z992 u24 24),(R Z4853 u96 96),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1989,(R (R Z5387 u86 86) u102 102),Z1989,Z1989⟩,⟨(R u88 Z2903 88),Z6440,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z382 88),Z3886,Z7375,(R u88 Z382 88)⟩,⟨Z1290,(R Z4981 u12 12),Z1290,Z1290⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5741 u96 96),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u122 Z3112 122),Z6722,(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z602,(R Z4263 u86 86),(R Z7655 u108 108),Z602⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5086 u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u113 Z2533 113),Z6018,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),Z6886,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3560,Z7043,(R u1 Z45 1)⟩,⟨(R u79 Z785 79),(R Z4610 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1826,(R (R Z5284 u84 84) u102 102),Z1826,Z1826⟩,⟨Z2757,Z6246,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z237 65),Z3759,Z7228,(R u65 Z237 65)⟩,⟨Z1082,(R (R Z4905 u12 12) u86 86),Z1082,Z1082⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5532 u96 96),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u113 Z2956 113),Z6488,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4068 u12 12),Z7447,(R u1 Z420 1)⟩,⟨(R u122 (R u94 Z1327 94) 122),(R (R Z5011 u12 12) u96 96),(R u122 (R u94 Z1327 94) 122),(R u122 (R u94 Z1327 94) 122)⟩,⟨Z2341,(R Z5790 u102 102),Z2341,Z2341⟩,⟨(R u127 Z3166 127),(R Z6759 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z643,Z4318,Z7739,Z643⟩,⟨Z1493,(R Z5143 u96 96),Z1493,Z1493⟩,⟨(R u113 Z2570 113),Z6066,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3323,Z6911,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,Z7098,(R u1 Z102 1)⟩,⟨Z888,(R (R Z4735 u12 12) u86 86),Z888,Z888⟩,⟨(R u104 Z1863 104),(R (R Z5318 u86 86) u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6298,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z284,Z3799,(R Z7260 u108 108),Z284⟩,⟨(R u88 Z1162 88),(R (R (R Z4928 u12 12) u84 84) u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2113 106),Z5572,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u122 (R u106 Z3010 106) 122),(R Z6584 u108 108),(R u122 (R u106 Z3010 106) 122),(R u122 (R u106 Z3010 106) 122)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4120 u12 12),Z7569,(R (R Z482 u12 12) u42 42)⟩,⟨Z1375,(R Z5035 u12 12),Z1375,Z1375⟩,⟨(R u106 Z2380 106),Z5862,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3217,Z6791,Z3217,Z3217⟩⟩,⟨⟨Z693,Z4404,(R Z7789 u108 108),Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5182,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),Z6112,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,Z6938,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3458,Z6995,(R u1 Z11 1)⟩,⟨(R u15 Z726 15),Z4508,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1736 u42 42),(R (R Z5226 u84 84) u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,Z6170,Z2678,Z2678⟩⟩,⟨⟨Z164,Z3661,Z7149,Z164⟩,⟨(R Z967 u84 84),(R (R Z4788 u86 86) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1930,(R (R Z5370 u86 86) u96 96),Z1930,Z1930⟩,⟨(R Z2881 u24 24),Z6409,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,Z7326,(R u79 Z341 79)⟩,⟨Z1256,(R Z4966 u12 12),Z1256,Z1256⟩,⟨(R Z2214 u47 47),(R Z5711 u96 96),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3088,(R Z6680 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4212 u84 84) u96 96),(R Z7623 u108 108),(R u79 Z539 79)⟩,⟨Z1407,(R Z5072 u84 84),Z1407,Z1407⟩,⟨(R u49 Z2517 49),Z5990,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3255 127),(R Z6858 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,Z7024,(R u65 Z32 65)⟩,⟨(R u79 Z752 79),(R Z4548 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1800,(R (R Z5267 u84 84) u96 96),Z1800,Z1800⟩,⟨(R u49 Z2719 49),(R Z6214 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3701,Z7190,Z194⟩,⟨Z1037,Z4862,Z1037,Z1037⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5392 u86 86),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u49 Z2926 49),Z6454,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3996,Z7395,(R u104 Z392 104)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z4989 u12 12),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2312,(R Z5752 u96 96),Z2312,Z2312⟩,⟨(R u63 Z3127 63),Z6728,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z612,(R Z4274 u86 86),Z7663,Z612⟩,⟨Z1465,(R Z5104 u96 96),Z1465,Z1465⟩,⟨(R u113 Z2537 113),Z6030,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6892,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,Z7050,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4648,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1833,(R Z5298 u84 84),Z1833,Z1833⟩,⟨Z2773,Z6260,Z2773,Z2773⟩⟩,⟨⟨Z247,Z3763,(R Z7233 u108 108),Z247⟩,⟨(R (R Z1097 u24 24) u30 30),(R (R Z4912 u12 12) u102 102),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z5537 u96 96),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u122 Z2995 122),Z6540,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4078 u12 12) u96 96),Z7458,(R u65 Z437 65)⟩,⟨(R u94 Z1331 94),(R Z5016 u12 12),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2345,(R Z5804 u102 102),Z2345,Z2345⟩,⟨(R (R Z3199 u30 30) u58 58),Z6767,(R (R Z3199 u30 30) u58 58),(R (R Z3199 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4334 u102 102),Z7745,(R u79 Z648 79)⟩,⟨(R u94 Z1536 94),Z5152,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2574 113),Z6080,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3327,Z6915,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,Z7105,(R u65 Z115 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4742 u12 12) u102 102),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1874,(R Z5330 u86 86),Z1874,Z1874⟩,⟨(R u63 Z2814 63),Z6310,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3816,Z7266,(R (R Z297 u86 86) u102 102)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z4934 u12 12) u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2167 106),Z5580,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u63 Z3019 63),Z6594,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z486,Z4130,Z7576,Z486⟩,⟨Z1382,(R Z5046 u12 12),Z1382,Z1382⟩,⟨(R (R Z2398 u102 102) u112 112),Z5902,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u122 (R u94 Z3221 94) 122),Z6819,(R u122 (R u94 Z3221 94) 122),(R u122 (R u94 Z3221 94) 122)⟩⟩,⟨⟨(R Z697 u30 30),Z4420,Z7805,(R Z697 u30 30)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5194 u84 84) u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2635 113),Z6124,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,Z6943,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z6999,(R u65 Z20 65)⟩,⟨(R u15 Z732 15),(R Z4515 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1761 u102 102),(R Z5235 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2685,Z6182,Z2685,Z2685⟩⟩,⟨⟨Z172,Z3670,Z7167,Z172⟩,⟨Z974,(R Z4797 u86 86),Z974,Z974⟩,⟨Z1934,(R Z5376 u86 86),Z1934,Z1934⟩,⟨(R (R Z2885 u24 24) u40 40),Z6416,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z3876,Z7335,Z349⟩,⟨Z1267,(R Z4971 u12 12),Z1267,Z1267⟩,⟨(R Z2236 u108 108),(R (R Z5717 u96 96) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3093 u58 58),Z6696,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4232 u84 84),Z7630,(R u79 Z551 79)⟩,⟨(R Z1418 u12 12),(R Z5076 u86 86),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2525 113),Z5998,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R Z6874 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,(R Z7029 u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z757 79),Z4568,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1813,(R Z5272 u84 84),Z1813,Z1813⟩,⟨(R u113 Z2733 113),Z6222,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3719,(R Z7197 u108 108),(R u1 Z211 1)⟩,⟨Z1063,(R Z4871 u102 102),Z1063,Z1063⟩,⟨(R u104 Z2009 104),Z5418,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2932 49),Z6464,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4016 u102 102),Z7424,(R u104 Z397 104)⟩,⟨(R u122 Z1318 122),(R Z4996 u12 12),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨(R Z2319 u47 47),(R Z5760 u102 102),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3151 127),Z6739,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4282 u86 86),(R Z7679 u108 108),(R Z616 u108 108)⟩,⟨(R u94 Z1478 94),Z5113,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2542 49),Z6038,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),Z6899,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,Z7065,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4692,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1847,(R Z5306 u84 84),Z1847,Z1847⟩,⟨Z2777,(R Z6274 u108 108),Z2777,Z2777⟩⟩,⟨⟨Z262,Z3769,Z7248,Z262⟩,⟨Z1141,(R Z4919 u12 12),Z1141,Z1141⟩,⟨Z2099,Z5549,Z2099,Z2099⟩,⟨(R u122 Z3002 122),Z6556,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4086 u12 12) u102 102),Z7464,(R u65 Z447 65)⟩,⟨Z1341,(R (R Z5021 u12 12) u102 102),Z1341,Z1341⟩,⟨(R u48 Z2351 48),(R Z5816 u102 102),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R Z3203 u30 30) u58 58),Z6775,(R (R Z3203 u30 30) u58 58),(R (R Z3203 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z659 79),Z4362,(R Z7760 u108 108),(R u79 Z659 79)⟩,⟨(R (R u94 Z1549 94) u96 96),(R Z5159 u102 102),(R (R u94 Z1549 94) u96 96),(R (R u94 Z1549 94) u96 96)⟩,⟨Z2594,Z6090,Z2594,Z2594⟩,⟨Z3352,Z6922,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7112,(R u65 Z126 65)⟩,⟨Z922,(R Z4751 u84 84),Z922,Z922⟩,⟨Z1886,(R Z5338 u86 86),Z1886,Z1886⟩,⟨(R u127 Z2837 127),Z6318,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3827,Z7270,(R u15 Z302 15)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4939 u12 12) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2171 106),(R Z5598 u96 96),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3045 127),(R Z6612 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z496,(R Z4146 u96 96),(R Z7592 u108 108),Z496⟩,⟨Z1389,(R Z5054 u12 12),Z1389,Z1389⟩,⟨(R u48 Z2467 48),Z5958,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u63 Z3234 63),(R Z6824 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4436 u102 102),(R Z7810 u108 108),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5198 u84 84) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2656,Z6136,Z2656,Z2656⟩,⟨Z3405,Z6965,Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z7006,(R u65 Z24 65)⟩,⟨(R u79 Z744 79),(R Z4522 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,(R Z5245 u84 84),Z1783,Z1783⟩,⟨(R Z2696 u84 84),Z6194,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z182,Z3680,Z7176,Z182⟩,⟨Z984,(R Z4827 u96 96),Z984,Z984⟩,⟨Z1944,(R Z5381 u86 86),Z1944,Z1944⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6432 u108 108),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3881,Z7341,(R (R Z376 u24 24) u40 40)⟩,⟨Z1285,(R Z4977 u12 12),Z1285,Z1285⟩,⟨Z2241,(R (R Z5723 u96 96) u102 102),Z2241,Z2241⟩,⟨(R u122 Z3101 122),Z6715,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨Z562,(R Z4252 u84 84),(R Z7647 u108 108),Z562⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5080 u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨(R u113 Z2529 113),(R Z6010 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3263 127),Z6879,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3540,Z7037,(R u1 Z41 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4590 u102 102),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1818,(R (R Z5277 u84 84) u102 102),Z1818,Z1818⟩,⟨(R u113 Z2744 113),Z6234,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,Z7217,(R u65 Z226 65)⟩,⟨(R Z1071 u86 86),Z4889,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2063 104),Z5509,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z6476 u108 108),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4058 u12 12) u86 86),Z7431,(R u1 Z408 1)⟩,⟨(R u122 Z1323 122),(R (R Z5006 u12 12) u96 96),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2330,Z5778,Z2330,Z2330⟩,⟨(R u127 Z3162 127),Z6752,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4306 u86 86),Z7685,(R u15 Z622 15)⟩,⟨(R u94 Z1482 94),Z5125,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2548 49),Z6054,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3318,Z6905,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z7074,Z88⟩,⟨Z864,Z4726,Z864,Z864⟩,⟨Z1854,(R Z5313 u86 86),Z1854,Z1854⟩,⟨Z2790,Z6282,Z2790,Z2790⟩⟩,⟨⟨Z269,Z3793,Z7253,Z269⟩,⟨(R u88 Z1156 88),(R (R Z4923 u12 12) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2107 u42 42),(R Z5557 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u122 Z3006 122),Z6564,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨Z455,(R Z4100 u12 12),(R Z7481 u108 108),Z455⟩,⟨Z1366,(R (R Z5027 u12 12) u102 102),Z1366,Z1366⟩,⟨(R u48 Z2362 48),Z5831,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3211,Z6783,Z3211,Z3211⟩⟩,⟨⟨Z678,Z4384,Z7766,Z678⟩,⟨Z1553,(R Z5164 u102 102),Z1553,Z1553⟩,⟨(R u49 Z2610 49),Z6104,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,Z6930,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7116,(R u65 Z130 65)⟩,⟨Z939,(R Z4759 u102 102),Z939,Z939⟩,⟨Z1912,(R Z5342 u86 86),Z1912,Z1912⟩,⟨(R u127 Z2847 127),(R Z6332 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3831,(R Z7285 u108 108),(R u15 Z317 15)⟩,⟨Z1238,(R (R Z4944 u12 12) u86 86),Z1238,Z1238⟩,⟨(R u122 (R u106 Z2181 106) 122),Z5615,(R u122 (R u106 Z2181 106) 122),(R u122 (R u106 Z2181 106) 122)⟩,⟨(R u127 Z3056 127),(R Z6654 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4155 u102 102),Z7597,(R u106 Z500 106)⟩,⟨Z1394,(R Z5059 u84 84),Z1394,Z1394⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z5966,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6839,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z710,Z4468,Z7837,Z710⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5203 u84 84) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2666,(R Z6150 u108 108),Z2666,Z2666⟩,⟨Z3417,Z6973,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3452,Z6980,(R u1 Z8 1)⟩,⟨(R u94 Z716 94),Z4490,Z7849,(R u94 Z716 94)⟩,⟨(R Z1733 u42 42),(R Z5222 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2671,Z6160,Z2671,Z2671⟩⟩,⟨⟨Z160,Z3647,Z7135,Z160⟩,⟨(R Z964 u84 84),(R Z4774 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1922 u102 102),(R (R (R Z5364 u86 86) u96 96) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2860,Z6344,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z3861,Z7304,(R u79 Z334 79)⟩,⟨Z1248,(R (R Z4951 u12 12) u86 86),Z1248,Z1248⟩,⟨Z2193,(R Z5657 u96 96),Z2193,Z2193⟩,⟨Z3068,(R Z6674 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z512,Z4188,(R Z7618 u108 108),Z512⟩,⟨Z1401,(R Z5067 u84 84),Z1401,Z1401⟩,⟨(R u49 Z2514 49),Z5980,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R Z6851 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3500,Z7013,(R u65 Z29 65)⟩,⟨(R u79 Z749 79),(R Z4542 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R (R Z5262 u84 84) u96 96),Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z6204,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3688,Z7184,(R Z191 u84 84)⟩,⟨(R Z995 u24 24),(R Z4854 u96 96),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1990,(R (R Z5388 u86 86) u102 102),Z1990,Z1990⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6442,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u88 Z385 88),Z3918,(R Z7389 u108 108),(R u88 Z385 88)⟩,⟨Z1291,(R (R Z4982 u12 12) u102 102),Z1291,Z1291⟩,⟨Z2295,(R Z5742 u96 96),Z2295,Z2295⟩,⟨Z3115,Z6723,Z3115,Z3115⟩⟩,⟨⟨Z603,(R Z4267 u86 86),Z7657,Z603⟩,⟨(R (R Z1446 u84 84) u96 96),(R Z5087 u86 86),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨(R u113 Z2534 113),Z6020,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z6888,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3561,Z7044,(R u65 Z62 65)⟩,⟨(R u79 Z786 79),(R Z4612 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1827,(R Z5286 u84 84),Z1827,Z1827⟩,⟨Z2767,Z6248,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z238 65),Z3760,Z7229,(R u65 Z238 65)⟩,⟨Z1083,(R Z4908 u12 12),Z1083,Z1083⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5533 u96 96) u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2958 113),Z6534,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4072 u12 12),Z7450,(R u1 Z426 1)⟩,⟨Z1328,(R (R Z5012 u12 12) u102 102),Z1328,Z1328⟩,⟨Z2342,(R Z5791 u102 102),Z2342,Z2342⟩,⟨Z3175,Z6760,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),Z4322,Z7742,(R u79 Z645 79)⟩,⟨Z1499,(R Z5146 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2571 113),Z6068,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3324,(R Z6912 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,Z7101,(R u1 Z103 1)⟩,⟨Z889,(R Z4737 u12 12),Z889,Z889⟩,⟨(R Z1868 u108 108),(R Z5327 u86 86),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6300,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3800,Z7261,(R Z294 u86 86)⟩,⟨Z1171,(R (R Z4929 u12 12) u84 84),Z1171,Z1171⟩,⟨(R u106 Z2115 106),Z5575,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u122 (R u106 Z3011 106) 122),Z6588,(R u122 (R u106 Z3011 106) 122),(R u122 (R u106 Z3011 106) 122)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4122 u84 84),Z7570,(R (R Z483 u12 12) u42 42)⟩,⟨Z1376,(R Z5042 u12 12),Z1376,Z1376⟩,⟨(R u106 Z2381 106),Z5882,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u94 Z3218 94),Z6806,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z694 u30 30),Z4412,Z7791,(R Z694 u30 30)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5186,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6118,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z6940,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3460,(R Z6996 u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z727 15),Z4512,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1737 u42 42),(R Z5229 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2679,Z6172,Z2679,Z2679⟩⟩,⟨⟨(R Z165 u12 12),Z3665,Z7150,(R Z165 u12 12)⟩,⟨Z969,(R Z4789 u86 86),Z969,Z969⟩,⟨Z1931,(R (R Z5371 u86 86) u96 96),Z1931,Z1931⟩,⟨(R (R Z2882 u24 24) u40 40),Z6410,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3873,Z7330,(R u79 Z343 79)⟩,⟨Z1259,(R (R Z4968 u12 12) u96 96),Z1259,Z1259⟩,⟨Z2229,(R Z5712 u96 96),Z2229,Z2229⟩,⟨Z3089,(R Z6682 u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z543 79),(R Z4214 u84 84),(R Z7625 u108 108),(R u79 Z543 79)⟩,⟨Z1409,(R Z5073 u86 86),Z1409,Z1409⟩,⟨(R u49 Z2518 49),Z5992,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),Z6859,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,Z7025,(R u65 Z34 65)⟩,⟨(R u79 Z753 79),(R Z4552 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,(R (R Z5268 u84 84) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R Z6216 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3703,Z7192,(R u1 Z199 1)⟩,⟨Z1046,Z4866,Z1046,Z1046⟩,⟨(R u104 Z2004 104),(R Z5406 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2927 49),Z6456,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4006 u96 96),Z7413,(R u88 Z393 88)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z4990 u12 12),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2313,(R Z5755 u102 102),Z2313,Z2313⟩,⟨(R u63 Z3128 63),Z6729,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4276 u86 86),Z7664,(R Z613 u108 108)⟩,⟨(R Z1469 u30 30),Z5105,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2538 113),Z6032,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z6893,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,Z7051,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4676,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1834,(R Z5301 u84 84),Z1834,Z1834⟩,⟨Z2774,Z6264,Z2774,Z2774⟩⟩,⟨⟨Z249,Z3764,Z7234,Z249⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z4915 u12 12),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2083,(R Z5540 u96 96),Z2083,Z2083⟩,⟨(R u122 (R u106 Z2997 106) 122),Z6546,(R u122 (R u106 Z2997 106) 122),(R u122 (R u106 Z2997 106) 122)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4080 u12 12) u96 96),Z7459,(R u65 Z440 65)⟩,⟨(R u122 (R u94 Z1332 94) 122),(R Z5018 u12 12),(R u122 (R u94 Z1332 94) 122),(R u122 (R u94 Z1332 94) 122)⟩,⟨Z2347,(R Z5805 u102 102),Z2347,Z2347⟩,⟨(R (R Z3200 u30 30) u58 58),Z6769,(R (R Z3200 u30 30) u58 58),(R (R Z3200 u30 30) u58 58)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4336 u102 102),Z7746,(R u79 Z656 79)⟩,⟨(R u94 Z1545 94),Z5155,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6082 u108 108),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3328,Z6917,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,Z7108,(R u65 Z116 65)⟩,⟨(R Z914 u84 84),(R Z4745 u12 12),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1875,(R (R Z5331 u86 86) u102 102),Z1875,Z1875⟩,⟨(R u63 Z2815 63),Z6312,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3817,(R Z7267 u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4935 u12 12) u84 84),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u122 (R u106 Z2168 106) 122),Z5584,(R u122 (R u106 Z2168 106) 122),(R u122 (R u106 Z2168 106) 122)⟩,⟨(R u63 Z3024 63),Z6596,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z488,Z4136,Z7588,Z488⟩,⟨Z1383,(R Z5048 u12 12),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5930,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u122 (R u94 Z3222 94) 122),Z6820,(R u122 (R u94 Z3222 94) 122),(R u122 (R u94 Z3222 94) 122)⟩⟩,⟨⟨Z702,Z4422,Z7806,Z702⟩,⟨(R Z1629 u30 30),(R (R Z5195 u84 84) u86 86),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2636 113),Z6130,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,Z6959,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,Z7001,(R u65 Z21 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4516 u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1765,(R (R Z5236 u84 84) u96 96),Z1765,Z1765⟩,⟨Z2687,Z6184,Z2687,Z2687⟩⟩,⟨⟨Z174,Z3671,Z7168,Z174⟩,⟨Z978,Z4813,Z978,Z978⟩,⟨Z1941,(R Z5377 u86 86),Z1941,Z1941⟩,⟨(R u104 Z2888 104),Z6420,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z353,Z3878,(R Z7338 u108 108),Z353⟩,⟨Z1273,(R Z4973 u12 12),Z1273,Z1273⟩,⟨(R Z2237 u108 108),(R (R Z5719 u96 96) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3094 u58 58),Z6702,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4242 u84 84),Z7643,(R u79 Z555 79)⟩,⟨Z1423,(R (R Z5077 u86 86) u96 96),Z1423,Z1423⟩,⟨(R u113 Z2526 113),Z6000,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R Z6875 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,Z7031,(R u1 Z38 1)⟩,⟨Z758,Z4578,Z758,Z758⟩,⟨Z1814,(R Z5274 u84 84),Z1814,Z1814⟩,⟨(R u113 Z2738 113),Z6224,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3729,Z7198,(R u1 Z213 1)⟩,⟨Z1064,(R Z4874 u102 102),Z1064,Z1064⟩,⟨(R u104 Z2010 104),Z5429,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6470,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4028,Z7426,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u94 Z1320 94),(R (R Z5002 u12 12) u96 96),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2326,Z5762,Z2326,Z2326⟩,⟨(R u127 Z3152 127),Z6745,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4290 u86 86),(R Z7680 u108 108),(R Z617 u108 108)⟩,⟨(R u94 Z1479 94),(R Z5116 u96 96),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2544 49),Z6040,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),Z6901,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,Z7066,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4698,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1848,(R Z5310 u84 84),Z1848,Z1848⟩,⟨Z2778,(R Z6276 u108 108),Z2778,Z2778⟩⟩,⟨⟨Z263,Z3771,Z7249,Z263⟩,⟨Z1142,(R Z4920 u12 12),Z1142,Z1142⟩,⟨Z2102,Z5550,Z2102,Z2102⟩,⟨(R u122 (R u106 Z3003 106) 122),Z6558,(R u122 (R u106 Z3003 106) 122),(R u122 (R u106 Z3003 106) 122)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4088 u12 12) u102 102),Z7465,(R u65 Z449 65)⟩,⟨Z1343,(R (R Z5023 u12 12) u102 102),Z1343,Z1343⟩,⟨(R u48 Z2352 48),Z5823,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u122 Z3208 122),Z6776,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4366,(R Z7761 u108 108),(R u79 Z660 79)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5160 u102 102),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u49 Z2597 49),Z6092,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3353,Z6924,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7113 u108 108),(R u65 Z127 65)⟩,⟨Z923,(R Z4752 u86 86),Z923,Z923⟩,⟨Z1894,(R Z5339 u86 86),Z1894,Z1894⟩,⟨(R u127 Z2840 127),Z6320,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3828,Z7279,(R u15 Z308 15)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z4941 u12 12) u86 86) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u122 (R u106 Z2172 106) 122),(R (R Z5599 u96 96) u102 102),(R u122 (R u106 Z2172 106) 122),(R u122 (R u106 Z2172 106) 122)⟩,⟨(R u127 Z3049 127),Z6616,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z497,(R Z4148 u96 96),Z7593,Z497⟩,⟨Z1390,(R Z5055 u12 12),Z1390,Z1390⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z5960,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨(R u63 Z3237 63),Z6825,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z707 94),Z4448,Z7812,(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5199 u84 84) u86 86) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2658,Z6138,Z2658,Z2658⟩,⟨Z3412,(R Z6966 u108 108),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,Z7007,(R u65 Z25 65)⟩,⟨(R u79 Z745 79),(R Z4524 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1786,(R Z5246 u84 84),Z1786,Z1786⟩,⟨(R Z2697 u84 84),Z6196,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z185,Z3682,Z7178,Z185⟩,⟨Z985,Z4836,Z985,Z985⟩,⟨(R Z1946 u40 40),(R (R Z5382 u86 86) u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u104 Z2897 104),Z6434,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3882,Z7354,(R (R Z377 u24 24) u40 40)⟩,⟨Z1286,(R Z4978 u12 12),Z1286,Z1286⟩,⟨(R u48 Z2247 48),(R (R Z5724 u96 96) u102 102),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3106,Z6716,Z3106,Z3106⟩⟩,⟨⟨Z593,(R Z4259 u86 86),Z7648,Z593⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5082 u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2530 113),(R Z6012 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z6881,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3542,Z7038,(R u1 Z42 1)⟩,⟨(R u15 Z766 15),(R Z4592 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1820,(R (R Z5279 u84 84) u102 102),Z1820,Z1820⟩,⟨(R u113 Z2745 113),Z6236,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3739,Z7218,(R u65 Z227 65)⟩,⟨(R Z1072 u86 86),Z4896,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2066 104),(R Z5510 u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2952 113),Z6480,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4060 u12 12) u86 86),Z7432,(R u1 Z411 1)⟩,⟨(R u122 Z1324 122),(R (R Z5007 u12 12) u96 96),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2331,Z5781,Z2331,Z2331⟩,⟨(R u127 Z3163 127),Z6754,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4308 u86 86),Z7733,(R u15 Z630 15)⟩,⟨(R u94 Z1483 94),(R Z5138 u96 96),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u49 Z2551 49),Z6056,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3319,Z6907,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,Z7080,(R u1 Z91 1)⟩,⟨Z875,Z4728,Z875,Z875⟩,⟨(R u104 Z1856 104),(R Z5314 u86 86),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2800 u102 102),Z6284,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z270,Z3794,Z7254,Z270⟩,⟨(R u88 Z1158 88),(R (R Z4924 u12 12) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),(R Z5558 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u122 (R u106 Z3007 106) 122),Z6570,(R u122 (R u106 Z3007 106) 122),(R u122 (R u106 Z3007 106) 122)⟩⟩,⟨⟨Z459,(R Z4104 u12 12),Z7484,Z459⟩,⟨Z1369,(R (R Z5028 u12 12) u102 102),Z1369,Z1369⟩,⟨(R u48 Z2363 48),Z5854,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u94 Z3212 94),Z6784,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z682,(R Z4388 u102 102),Z7773,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5166,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z6106,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z6934,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3641,Z7128,Z139⟩,⟨Z940,Z4766,Z940,Z940⟩,⟨Z1917,(R (R Z5343 u86 86) u102 102),Z1917,Z1917⟩,⟨(R u127 Z2849 127),Z6334,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3832,Z7287,(R u15 Z318 15)⟩,⟨Z1239,(R (R Z4946 u12 12) u86 86),Z1239,Z1239⟩,⟨(R u122 (R u106 Z2182 106) 122),(R Z5623 u102 102),(R u122 (R u106 Z2182 106) 122),(R u122 (R u106 Z2182 106) 122)⟩,⟨(R u127 Z3057 127),(R Z6656 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z501 106),Z4168,Z7599,(R u106 Z501 106)⟩,⟨Z1395,(R Z5060 u84 84),Z1395,Z1395⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z5968,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R u127 Z3248 127),Z6840,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4470 u96 96),Z7840,(R u94 Z711 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5205 u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2667,(R Z6152 u108 108),Z2667,Z2667⟩,⟨Z3418,Z6974,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38110 ok38110)
