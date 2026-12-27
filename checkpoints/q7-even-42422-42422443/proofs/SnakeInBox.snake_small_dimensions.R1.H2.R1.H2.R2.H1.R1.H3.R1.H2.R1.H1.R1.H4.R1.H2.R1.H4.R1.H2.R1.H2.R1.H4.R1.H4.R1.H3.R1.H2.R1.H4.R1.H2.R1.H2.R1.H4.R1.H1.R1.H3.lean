import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s14668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7785480287) (lf 57349) (lf 57349)) (lf 1695945) (lf 3506479) (lf 1135020364117164060)) (node (node (lf 9346855575561) (lf 76973599031308) (lf 9346855575561) (lf 9346855575561)) (lf 68725987057693) (lf 3178861) (lf 1135009369000722476)) (node (node (lf 88859811120682653817520134) (lf 891806189405896746) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1974511) (lf 927820693310373904) (lf 1117010368754810966)) (node (node (lf 68723570860077) (lf 120953527566392) (lf 68723570860077) (lf 68723570860077)) (lf 2105535) (lf 1080966172666970136) (lf 122606955954218))) (node (node (node (lf 4764917767) (lf 7969759126551875895304) (lf 4764917767) (lf 4764917767)) (lf 12470512451469747699730) (lf 3547567) (lf 105557411594280)) (node (node (lf 48932092846089) (lf 76973599457292) (lf 48932092846089) (lf 48932092846089)) (lf 778319) (lf 3424633) (lf 1080983764853276716)) (node (node (lf 12483649674) (lf 4026990642) (lf 12483649674) (lf 12483649674)) (lf 16577650871) (lf 1135017066924834832) (lf 9298276019115222040654)) (node (node (lf 11806492703664705601568) (lf 111057654333500) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 8657838145) (lf 1135026961187029016) (lf 14966227004))) (node (node (node (lf 9740061023700435124228) (lf 990866690986704904) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 135804116066455) (lf 3359055) (lf 1116994970222805032)) (node (node (lf 270351) (lf 972868784883204134) (lf 270351) (lf 270351)) (lf 7047274567) (lf 79166716444688) (lf 1080973873946427446)) (node (node (lf 16107552912) (lf 7785185330) (lf 16107552912) (lf 16107552912)) (lf 8389615675) (lf 123151744991256) (lf 74774576095240)) (node (node (lf 12027736546106338197510) (lf 118754504278084) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 3318163) (lf 95660598984732) (lf 909835982755938374))) (node (node (node (lf 13624500363) (lf 747674511205515276) (lf 13624500363) (lf 13624500363)) (lf 16711950553) (lf 3277149) (lf 1117012562409111592)) (node (node (lf 2214797329) (lf 945849385739501610) (lf 2214797329) (lf 2214797329)) (lf 7584211051) (lf 109960826683408) (lf 927851487286640704)) (node (node (lf 66524279136281) (lf 108856349327416) (lf 66524279136281) (lf 66524279136281)) (lf 140754468946140) (lf 13422133272) (lf 122604942688268)) (node (node (lf 12175328513094792527882) (lf 118755041312856) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3375389) (lf 1116994970222805020) (lf 990907373118521426)))) (node (node (node (node (lf 548869) (lf 6124949611188743929864) (lf 548869) (lf 548869)) (lf 13893181585) (lf 3424567) (lf 1008926169741606940)) (node (node (lf 1224996691971784712) (lf 990868890009960460) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 139103322218715) (lf 3375473) (lf 1116998268757737516)) (node (node (lf 12215181446) (lf 93465468239914) (lf 12215181446) (lf 12215181446)) (lf 7718199347) (lf 1134986279256424464) (lf 1117012567778066522)) (node (node (lf 68723839311901) (lf 7785513016) (lf 68723839311901) (lf 68723839311901)) (lf 2023647) (lf 1080969471201902616) (lf 6375899192))) (node (node (node (lf 13355786375) (lf 74773770420232) (lf 13355786375) (lf 13355786375)) (lf 14832836819) (lf 3260741) (lf 123151745122344)) (node (node (lf 10330573028833030774792) (lf 765703203097755686) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1827023) (lf 3219847) (lf 1135030259721961516)) (node (node (lf 59927477723149) (lf 7248216114) (lf 59927477723149) (lf 59927477723149)) (lf 66528305946681) (lf 8855446040869469945872) (lf 9150593986731289870426)) (node (node (lf 581699) (lf 118754235842620) (lf 581699) (lf 581699)) (lf 17249050817) (lf 1117024657037197336) (lf 122609103093828))) (node (node (node (lf 109960827576454) (lf 972852293282758664) (lf 109960827576454) (lf 109960827576454)) (lf 9076798002144061472918) (lf 3162451) (lf 1116998268757737512)) (node (node (lf 1319067) (lf 91267250225190) (lf 1319067) (lf 1319067)) (lf 66528037642281) (lf 837748699420622864) (lf 9298276005921082507318)) (node (node (lf 1499191) (lf 120953259130930) (lf 1499191) (lf 1499191)) (lf 16846119099) (lf 2953117720) (lf 76972189843468)) (node (node (lf 118210990497927) (lf 120954064437316) (lf 118210990497927) (lf 118210990497927)) (lf 3293449) (lf 113254932512796) (lf 108858631249990))) (node (node (node (lf 9887652990688889487364) (lf 7969759128750899150860) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 51133398278219) (lf 3440993) (lf 1117024657037197352)) (node (node (lf 6509830161) (lf 909820588183715882) (lf 6509830161) (lf 6509830161)) (lf 7449731119) (lf 1080943082922541072) (lf 1135017070146060352)) (node (node (lf 66524279021593) (lf 7248314424) (lf 66524279021593) (lf 66524279021593)) (lf 16980590812) (lf 131948911886360) (lf 1004413778718703654)) (node (lf 119860593516682) (lf 3522845) (lf 1008911876090232860) (lf 122609640243282)))) (node (node (node (node (lf 1138823) (lf 630578721601978376) (lf 1138823) (lf 1138823)) (lf 1974497) (lf 3359035) (lf 1117015860944044060)) (node (node (lf 1187981) (lf 76972793823244) (lf 1187981) (lf 1187981)) (lf 1843421) (lf 3506545) (lf 131954818023468)) (node (node (lf 57728185999369) (lf 945849388021465130) (lf 57728185999369) (lf 57728185999369)) (lf 204517216788594) (lf 8855274904083629555728) (lf 1135030264822464608)) (node (node (lf 516151) (lf 118753161936956) (lf 516151) (lf 516151)) (lf 8658067569) (lf 123158724870168) (lf 120952655151160))) (node (node (node (lf 13356032135) (lf 909801896486043656) (lf 13356032135) (lf 13356032135)) (lf 14765719762) (lf 3227975) (lf 109962840096808)) (node (node (lf 3959644179) (lf 91263492096038) (lf 3959644179) (lf 3959644179)) (lf 106390194929471084095537184) (lf 3473789) (lf 927851486078681134)) (node (node (lf 11745452199) (lf 115454224334898) (lf 11745452199) (lf 11745452199)) (lf 113643749955258445145505848) (lf 9298275985030361579536) (lf 9298240000213807661152)) (node (node (lf 178125514752004) (lf 120953527566396) (lf 178125514752004) (lf 178125514752004)) (lf 17248952513) (lf 100059182333980) (lf 120952655151172))) (node (node (node (lf 5033271307) (lf 74774039298056) (lf 5033271307) (lf 5033271307)) (lf 53332287348761) (lf 3359063) (lf 131954818023464)) (node (node (lf 1826971) (lf 972868786225610790) (lf 1826971) (lf 1826971)) (lf 7315742795) (lf 1008885487810838544) (lf 1080973874214862906)) (node (node (lf 135252682399910) (lf 7785513010) (lf 135252682399910) (lf 135252682399910)) (lf 70926889492573) (lf 113254932480024) (lf 945832893937762316)) (node (node (lf 117661570228358) (lf 972886378948526150) (lf 117661570228358) (lf 117661570228358)) (lf 3375377) (lf 131948911886364) (lf 945866978798223434))) (node (node (node (lf 1140973575) (lf 76969840885772) (lf 1140973575) (lf 1140973575)) (lf 9224371956933029675210) (lf 3539297) (lf 864791188308672556)) (node (node (lf 123158188531856) (lf 93465736577066) (lf 123158188531856) (lf 123158188531856)) (lf 62129856946281) (lf 819734300642836496) (lf 9298239982621621616704)) (node (node (lf 94905178124558541550600218) (lf 972888576092618808) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1007735) (lf 864791188308672536) (lf 105014501474342)) (node (lf 14765605004) (lf 3162407) (lf 113263120072732) (lf 118754504335448)))) (node (node (node (node (lf 4630618117) (lf 747672312182259720) (lf 4630618117) (lf 4630618117)) (lf 15101141137) (lf 3408193) (lf 1135043453861691420)) (node (node (lf 5838675991) (lf 972854492574449676) (lf 5838675991) (lf 5838675991)) (lf 1826911) (lf 3309941) (lf 1008923970718318636)) (node (node (lf 90068884532266470469812234) (lf 990885384295252010) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8121147479) (lf 981894679593959440) (lf 8265105228598277226574)) (node (node (lf 1564855) (lf 7785185340) (lf 1564855) (lf 1564855)) (lf 8658034785) (lf 1080977167783411736) (lf 14965833788))) (node (node (node (lf 13745036271621) (lf 74774038904840) (lf 13745036271621) (lf 13745036271621)) (lf 47834326425623) (lf 3244363) (lf 1080963973643681832)) (node (node (lf 51131384569869) (lf 91267250192422) (lf 51131384569869) (lf 51131384569869)) (lf 9445746397716005191840) (lf 1008885487810928656) (lf 9150512897748741242926)) (node (node (lf 12953444497) (lf 7785119794) (lf 12953444497) (lf 12953444497)) (lf 16712122584) (lf 105557411463192) (lf 630578720997998600)) (node (node (lf 1630279) (lf 7785513020) (lf 1630279) (lf 1630279)) (lf 3219847) (lf 123151745089564) (lf 7248535620))) (node (node (node (lf 10403029131) (lf 747674507984289804) (lf 10403029131) (lf 10403029131)) (lf 15101272279) (lf 3391835) (lf 1117005965339246632)) (node (node (lf 2214830105) (lf 91267250585638) (lf 2214830105) (lf 2214830105)) (lf 1639378441600868458) (lf 79167521783824) (lf 9150593969139103825978)) (node (node (lf 35737953558553) (lf 120952453562424) (lf 35737953558553) (lf 35737953558553)) (lf 68726792364093) (lf 136347495235608) (lf 1004423672578670604)) (node (node (lf 118760746303624) (lf 111058459885642) (lf 118760746303624) (lf 118760746303624)) (lf 3490065) (lf 1135002771930857500) (lf 990902975072010314))) (node (node (node (lf 11745222795) (lf 76970377805836) (lf 11745222795) (lf 11745222795)) (lf 1810525) (lf 3309923) (lf 1135007169977434156)) (node (node (lf 1368103) (lf 972870983906459690) (lf 1368103) (lf 1368103)) (lf 1657386792662171752) (lf 1116971880478474256) (lf 1117005970708299854)) (node (node (lf 1126004372998013082) (lf 118754235842616) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 2105595) (lf 1080963973643681816) (lf 122606955561002)) (node (lf 12322920488879339945998) (lf 3162411) (lf 136352864600092) (lf 122610311331932))))) (node (node (node (node (node (lf 90117) (lf 14966227048) (lf 90117) (lf 90117)) (lf 1843407) (lf 3522863) (lf 1008923970718318620)) (node (node (lf 18143082815497) (lf 76970377838604) (lf 18143082815497) (lf 18143082815497)) (lf 1567320846489067610) (lf 3244397) (lf 109964048203820)) (node (node (lf 88859811120685952352403462) (lf 909820588183814186) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 2105585) (lf 1008885487811002384) (lf 1135024767264325718)) (node (node (lf 68723570860061) (lf 120954064437304) (lf 68723570860061) (lf 68723570860061)) (lf 2056439) (lf 1116994970222805016) (lf 122610311200818))) (node (node (node (lf 4765048839) (lf 765686710423339016) (lf 4765048839) (lf 4765048839)) (lf 12470512453668770955282) (lf 3178821) (lf 13422133288)) (node (node (lf 10330573015638421454856) (lf 765703199876530214) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1843423) (lf 3449251) (lf 1135026961187029036)) (node (node (lf 33538124898317) (lf 4563861554) (lf 33538124898317) (lf 33538124898317)) (lf 2039929) (lf 9298086833846011674640) (lf 8265123247394833252438)) (node (node (lf 11806492703664705568800) (lf 111058459639868) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 17249050873) (lf 1080987063388209176) (lf 108858027065412))) (node (node (node (lf 9740061028098481635332) (lf 74773770502152) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 9076798002144061571270) (lf 3408207) (lf 1135009369000722472)) (node (node (lf 221199) (lf 990883183661121574) (lf 221199) (lf 221199)) (lf 7047274535) (lf 79167521751056) (lf 1117002670965456950)) (node (node (lf 16107700368) (lf 945866977925742642) (lf 16107700368) (lf 16107700368)) (lf 8255135803) (lf 131948911755288) (lf 1004393985764278284)) (node (node (lf 12027736550504384708614) (lf 118755041148996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 3326211) (lf 100059182366748) (lf 1004413780866187334))) (node (node (node (lf 1155085) (lf 747674511742386188) (lf 1155085) (lf 1155085)) (lf 16711885001) (lf 3318163) (lf 1080987063388209192)) (node (node (lf 4362346521) (lf 93466273398826) (lf 4362346521) (lf 4362346521)) (lf 7584211047) (lf 927820693310242832) (lf 1008916280579457088)) (node (node (lf 35737953443865) (lf 111055641018424) (lf 35737953443865) (lf 35737953443865)) (lf 17181942010) (lf 113254932512792) (lf 105014500982822)) (node (node (lf 12175328519691862294538) (lf 120953527664732) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 3391773) (lf 1135009369000722460) (lf 1004423677276291154)))) (node (node (node (node (lf 155655) (lf 630578718380752904) (lf 155655) (lf 155655)) (lf 1843401) (lf 3178809) (lf 1117012562409111580)) (node (node (lf 1224996691971768328) (lf 76972793757708) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 1810651) (lf 3441009) (lf 1135012667535654956)) (node (node (lf 31338833174537) (lf 93465736675370) (lf 31338833174537) (lf 31338833174537)) (lf 68727597867123) (lf 7895990169053459496976) (lf 1135026966287581274)) (node (node (lf 68723570745373) (lf 108856349327420) (lf 68723570745373) (lf 68723570745373)) (lf 2023615) (lf 1116998268757737496) (lf 14965833784))) (node (node (node (lf 13355835527) (lf 74774575726600) (lf 13355835527) (lf 13355835527)) (lf 1777875) (lf 3293509) (lf 131948911886376)) (node (node (lf 1269787) (lf 765703203903062054) (lf 1269787) (lf 1269787)) (lf 1843297) (lf 3391869) (lf 1117024657037197356)) (node (node (lf 1433647) (lf 7785087026) (lf 1433647) (lf 1433647)) (lf 66527500640313) (lf 9298167898639304491024) (lf 9298167939321234718810)) (node (node (lf 614467) (lf 118754504278076) (lf 614467) (lf 614467)) (lf 17249018097) (lf 1135039055815114776) (lf 115455096930372))) (node (node (node (lf 13422952585) (lf 972852293551194120) (lf 13422952585) (lf 13422952585)) (lf 9076798001593970114710) (lf 3227987) (lf 113263120072744)) (node (node (lf 1319063) (lf 91266444984358) (lf 1319063) (lf 1319063)) (lf 1621361844068098150) (lf 864770297587499024) (lf 900825491073138746)) (node (node (lf 31339772796967) (lf 120954064437298) (lf 31339772796967) (lf 31339772796967)) (lf 2072701) (lf 100059182333976) (lf 1004411577950584844)) (node (node (lf 963883583378350214) (lf 7248609348) (lf 963883583378350214) (lf 963883583378350214)) (lf 3326217) (lf 117653515894812) (lf 108858899685446))) (node (node (node (lf 9887652997285959254020) (lf 765688909446594572) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 104576584825608357357961242) (lf 3473761) (lf 1135039055815114792)) (node (node (lf 6510092321) (lf 972870983906426922) (lf 6510092321) (lf 6510092321)) (lf 16175194319) (lf 1116971880478375952) (lf 9298140903429819285568)) (node (node (lf 11511308765289750265880) (lf 7785185336) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 17181941980) (lf 136347495268376) (lf 990883183862710310)) (node (lf 1810635) (lf 3359007) (lf 1080969471201902620) (lf 990910671653404760)))) (node (node (node (node (lf 1130630) (lf 6272640657369000624136) (lf 1130630) (lf 1130630)) (lf 1843345) (lf 3506491) (lf 1135030259721961500)) (node (node (lf 1187977) (lf 76973062258700) (lf 1187977) (lf 1187977)) (lf 16980386013) (lf 3539313) (lf 136352864600108)) (node (node (lf 1400875) (lf 8117540263416377835562) (lf 1400875) (lf 1400875)) (lf 204517485224050) (lf 900825488254566416) (lf 1117024662405972080)) (node (node (lf 516143) (lf 120952453627964) (lf 516143) (lf 516143)) (lf 8658067553) (lf 131954818023448) (lf 122610311200824))) (node (node (node (lf 1122313) (lf 972852292208754696) (lf 1122313) (lf 1122313)) (lf 1761367) (lf 3293511) (lf 1135002771930857512)) (node (node (lf 6107389979) (lf 91264028966950) (lf 6107389979) (lf 6107389979)) (lf 12987084341976450695200) (lf 3359103) (lf 1008916279371497518)) (node (node (lf 11745419407) (lf 120952453562418) (lf 11745419407) (lf 11745419407)) (lf 140754200477912) (lf 2684583960) (lf 9298276029010826690656)) (node (node (lf 178125514752004) (lf 120954064437308) (lf 178125514752004) (lf 178125514752004)) (lf 17248821441) (lf 102258474024988) (lf 122610311200836))) (node (node (node (lf 2885902347) (lf 74774576168968) (lf 2885902347) (lf 2885902347)) (lf 66526426882073) (lf 3424599) (lf 136352864600104)) (node (node (lf 1826967) (lf 972868786762481702) (lf 1826967) (lf 1826967)) (lf 7315742763) (lf 1080943082922508304) (lf 1117002671233892410)) (node (node (lf 135252682399894) (lf 4563894328) (lf 135252682399894) (lf 135252682399894)) (lf 68727329366109) (lf 117653515862040) (lf 1004418175020449804)) (node (node (lf 14564270279) (lf 108858899759174) (lf 14564270279) (lf 14564270279)) (lf 3408145) (lf 136347495268380) (lf 1004418179181199434))) (node (node (node (lf 3154255887) (lf 76970377756684) (lf 3154255887) (lf 3154255887)) (lf 8191345281055680184474) (lf 3162467) (lf 1008906378532012076)) (node (node (lf 319523) (lf 93466273447978) (lf 319523) (lf 319523)) (lf 70926084186217) (lf 109960826781712) (lf 981897981886939214)) (node (node (lf 104466155389082) (lf 111058459639864) (lf 104466155389082) (lf 104466155389082)) (lf 1007727) (lf 109963377033240) (lf 122606687518758)) (node (lf 1695823) (lf 3211559) (lf 119860189937692) (lf 122610042962008)))) (node (node (node (node (lf 1105927) (lf 747672312719130632) (lf 1105927) (lf 1105927)) (lf 1080987069697294480) (lf 3473729) (lf 95660598984744)) (node (node (lf 14429642887) (lf 972854493111320588) (lf 14429642887) (lf 14429642887)) (lf 794719) (lf 3342709) (lf 1080981565829988396)) (node (node (lf 90068884532267569981440010) (lf 93465736970282) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 8121147447) (lf 1008916277358231568) (lf 9298122896727891165262)) (node (node (lf 1564847) (lf 909835981346619452) (lf 1564847) (lf 1564847)) (lf 8658034753) (lf 1135020364117164056) (lf 122609640030268))) (node (node (node (lf 22541129293829) (lf 74774575775752) (lf 22541129293829) (lf 22541129293829)) (lf 103367511432038939215151126) (lf 3260747) (lf 1116992771199516712)) (node (node (lf 10478164982626875817996) (lf 91264028999718) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 876647) (lf 131948911812632) (lf 900825490804703286)) (node (node (lf 16174817455) (lf 120952453627954) (lf 16174817455) (lf 16174817455)) (lf 140754200477912) (lf 13422002200) (lf 74773166587912)) (node (node (lf 47834057990151) (lf 111057654333508) (lf 47834057990151) (lf 47834057990151)) (lf 3252619) (lf 131948911853596) (lf 14966161476))) (node (node (node (lf 11476770955) (lf 747674508521160716) (lf 11476770955) (lf 11476770955)) (lf 14564384969) (lf 3490139) (lf 1135020364117164072)) (node (node (lf 2214830097) (lf 91267250618406) (lf 2214830097) (lf 2214830097)) (lf 1639371844329750572) (lf 79167790219280) (lf 9298167921729048674362)) (node (node (lf 66524816023607) (lf 6979813432) (lf 66524816023607) (lf 66524816023607)) (lf 114852675792889672658419772) (lf 138546786926616) (lf 76973062479884)) (node (node (lf 1663051) (lf 111058459918410) (lf 1663051) (lf 1663051)) (lf 3522833) (lf 1008906378532012060) (lf 111057654505546))) (node (node (node (lf 11745222791) (lf 972854491232010252) (lf 11745222791) (lf 11745222791)) (lf 68725987057755) (lf 3178857) (lf 109963645501484)) (node (node (lf 30239724216359) (lf 990885382684377130) (lf 30239724216359) (lf 30239724216359)) (lf 1657395039200723052) (lf 1134986279256391696) (lf 1135020369217814606)) (node (node (lf 35738222026797) (lf 118754504278072) (lf 35738222026797) (lf 35738222026797)) (lf 2105591) (lf 1116992771199516696) (lf 1004418177033715754)) (node (lf 12322920488879339913230) (lf 3244331) (lf 138551887888412) (lf 122610311397468))))) (node (node (node (node (node (lf 155653) (lf 7785513055) (lf 155653) (lf 155653)) (lf 1974479) (lf 3162419) (lf 1080981565829988380)) (node (node (lf 1224988445433233416) (lf 891789696731414540) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 1567320846287716380) (lf 3260781) (lf 1008911876090232876)) (node (node (lf 12215238823) (lf 945849385739649066) (lf 12215238823) (lf 12215238823)) (lf 7852679251) (lf 1080943082922672144) (lf 1008926176720978010)) (node (node (lf 35738221912093) (lf 7248609336) (lf 35738221912093) (lf 35738221912093)) (lf 2056415) (lf 109964048203800) (lf 14966128690))) (node (node (node (lf 10134560903) (lf 765686711228645384) (lf 10134560903) (lf 10134560903)) (lf 14698602707) (lf 3195205) (lf 113254932512808)) (node (node (lf 10330573028833030774806) (lf 765703200144965670) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1827035) (lf 3506553) (lf 1080987063388209196)) (node (node (lf 59927477723179) (lf 118753161838642) (lf 59927477723179) (lf 59927477723179)) (lf 66528306077785) (lf 8265105194513416765456) (lf 9150593984532266614870)) (node (node (lf 140750441922720) (lf 115455700910140) (lf 140750441922720) (lf 140750441922720)) (lf 17249050865) (lf 1117015860944044056) (lf 122608834625604))) (node (node (node (lf 9664798854) (lf 74774038937608) (lf 9664798854) (lf 9664798854)) (lf 8191327264458147414166) (lf 3490127) (lf 109964048203816)) (node (node (lf 188431) (lf 91266444918822) (lf 188431) (lf 188431)) (lf 6912794663) (lf 79167790186512) (lf 9150593966940080570422)) (node (node (lf 11289920813158002606098) (lf 115455700910130) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 16980599003) (lf 136347495137304) (lf 1004396184787566604)) (node (node (lf 98531217821735768159698950) (lf 120953259130948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3350935) (lf 105557411594268) (lf 990900776048754758))) (node (node (node (lf 24740957921293) (lf 765688906225369100) (lf 24740957921293) (lf 24740957921293)) (lf 1117015867454570696) (lf 3375457) (lf 1117015860944044072)) (node (node (lf 6509830169) (lf 93462515351594) (lf 6509830169) (lf 6509830169)) (lf 7584211023) (lf 963849490866077712) (lf 1080973874617516096)) (node (node (lf 66524816023593) (lf 118753161936952) (lf 66524816023593) (lf 66524816023593)) (lf 140754468946140) (lf 117653515894808) (lf 105014501015590)) (node (node (lf 14698537163) (lf 120954064535644) (lf 14698537163) (lf 14698537163)) (lf 3473693) (lf 109964048203804) (lf 122609640210514)))) (node (node (node (node (lf 155659) (lf 630578718649188360) (lf 155659) (lf 155659)) (lf 1974473) (lf 3309881) (lf 1135026961187029020)) (node (node (lf 9731940489) (lf 76973599064076) (lf 9731940489) (lf 9731940489)) (lf 16980353243) (lf 3457393) (lf 113263120072748)) (node (node (lf 57728185999399) (lf 93466273546282) (lf 57728185999399) (lf 57728185999399)) (lf 1675407239156768882) (lf 900822189719633936) (lf 1080987069293920352)) (node (node (lf 532543) (lf 111055641018428) (lf 532543) (lf 532543)) (lf 9445859000902036996286) (lf 113263120072728) (lf 122609103093816))) (node (node (node (lf 11208417415) (lf 74770817679368) (lf 11208417415) (lf 11208417415)) (lf 1810643) (lf 3342661) (lf 136347495268392)) (node (node (lf 3959660571) (lf 91266713272358) (lf 3959660571) (lf 3959660571)) (lf 12987084341976450695256) (lf 3416479) (lf 1135039055815114796)) (node (node (lf 11142328850567594852366) (lf 4563894322) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 113643749955258445950943288) (lf 9150666003643397701648) (lf 9298276025712291807322)) (node (node (lf 680003) (lf 118755041148988) (lf 680003) (lf 680003)) (lf 17249018081) (lf 1135043453861691416) (lf 122609640030276))) (node (node (node (lf 1138699) (lf 990866692060708872) (lf 1138699) (lf 1138699)) (lf 1777753) (lf 3277139) (lf 117661166649384)) (node (node (lf 1826977) (lf 91266713419814) (lf 1826977) (lf 1826977)) (lf 1621357445551800360) (lf 109960826650640) (lf 9150449853951027707962)) (node (node (lf 93696104730989123407757334) (lf 7248609330) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 68727732019293) (lf 105557411561496) (lf 909804096918732812)) (node (node (lf 113263121064070) (lf 7785480260) (lf 113263121064070) (lf 113263121064070)) (lf 3244301) (lf 119852807585820) (lf 108859436556358))) (node (node (node (lf 9664831626) (lf 765688910251900940) (lf 9664831626) (lf 9664831626)) (lf 104576584825608357357895706) (lf 3490145) (lf 1135043453861691432)) (node (node (lf 12953329809) (lf 990885382684344362) (lf 12953329809) (lf 12953329809)) (lf 16040714415) (lf 1134986279256293392) (lf 9150593972437638709312)) (node (node (lf 33539064487979) (lf 972886377069330488) (lf 33539064487979) (lf 33539064487979)) (lf 1056891) (lf 138546786959384) (lf 1004423674323501094)) (node (lf 1663117) (lf 3473695) (lf 1116998268757737500) (lf 1004423677678944344)))) (node (node (node (node (lf 872488965) (lf 747672308961034248) (lf 872488965) (lf 872488965)) (lf 1974417) (lf 3522875) (lf 1117024657037197340)) (node (node (lf 5570453523) (lf 76973599129612) (lf 5570453523) (lf 5570453523)) (lf 16980386013) (lf 3178869) (lf 138551887888428)) (node (node (lf 32438747504683) (lf 972870984980430890) (lf 32438747504683) (lf 32438747504683)) (lf 204517485248629) (lf 7896071233846752313360) (lf 1135039060915486832)) (node (node (lf 1581247) (lf 6979878972) (lf 1581247) (lf 1581247)) (lf 8658067521) (lf 136352864600088) (lf 14966128696))) (node (node (node (lf 22541129293831) (lf 990866690986672136) (lf 22541129293831) (lf 22541129293831)) (lf 48934106587207) (lf 3162443) (lf 864791188308672552)) (node (node (lf 14698111115) (lf 972868784883171366) (lf 14698111115) (lf 14698111115)) (lf 12987084341976450662432) (lf 3383707) (lf 1080973873409556526)) (node (node (lf 16040452263) (lf 6979813426) (lf 16040452263) (lf 16040452263)) (lf 17181909238) (lf 2953019416) (lf 9298276037806919712880)) (node (node (lf 178125514752004) (lf 7248609340) (lf 178125514752004) (lf 178125514752004)) (lf 3162371) (lf 13422100508) (lf 6980100164))) (node (node (node (lf 5033517067) (lf 74774576201736) (lf 5033517067) (lf 5033517067)) (lf 66526963769369) (lf 3277145) (lf 138551887888424)) (node (node (lf 8191210140627507527822) (lf 990883185271996454) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 7181262891) (lf 1116971880478343184) (lf 1135017069743407162)) (node (node (lf 1107989974220062870) (lf 115454224334904) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 68727329366077) (lf 123151745089560) (lf 1004421473555382284)) (node (node (lf 13490512009) (lf 108859436630086) (lf 13490512009) (lf 13490512009)) (lf 3440913) (lf 138546786959388) (lf 972888576562495562))) (node (node (node (lf 5301739535) (lf 76973598982156) (lf 5301739535) (lf 5301739535)) (lf 9224371956933029675162) (lf 3228003) (lf 1080963973643681836)) (node (node (lf 352291) (lf 93463052255274) (lf 352291) (lf 352291)) (lf 13577380161132323242088) (lf 1008885487810969616) (lf 1008919579651211342)) (node (node (lf 137451705688234) (lf 115456506216504) (lf 137451705688234) (lf 137451705688234)) (lf 974959) (lf 927841584031383576) (lf 122606955462698)) (node (lf 61028197556295) (lf 3309863) (lf 123158724870172) (lf 120953259155548)))) (node (node (node (node (lf 2617319431) (lf 765686707202113544) (lf 2617319431) (lf 2617319431)) (lf 1728595) (lf 3506497) (lf 100059182366760)) (node (node (lf 14429905047) (lf 76973062553612) (lf 14429905047) (lf 14429905047)) (lf 778331) (lf 3252619) (lf 1117010363385823276)) (node (node (lf 12483674283) (lf 93466273841194) (lf 12483674283) (lf 12483674283)) (lf 16712130775) (lf 1080973871396290576) (lf 8265123242996786741326)) (node (node (lf 1581121) (lf 945864778902454332) (lf 1581121) (lf 1581121)) (lf 8657969249) (lf 1008926169741606936) (lf 122610311200828))) (node (node (node (lf 22541666164741) (lf 74771354583048) (lf 22541666164741) (lf 22541666164741)) (lf 103367511432038939215052822) (lf 3293515) (lf 1135007169977434152)) (node (node (lf 10478164998020239958042) (lf 891803990382575654) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 942187) (lf 131948912074776) (lf 9150449851752004452406)) (node (node (lf 12886327440) (lf 6979878962) (lf 12886327440) (lf 12886327440)) (lf 17181909208) (lf 113254932381720) (lf 990866691188293640)) (node (node (lf 12027736550504854511682) (lf 111057922768964) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 3260675) (lf 136347495235612) (lf 7785406532))) (node (node (node (lf 13624254603) (lf 7969741114352389636108) (lf 13624254603) (lf 13624254603)) (lf 16711885015) (lf 3178845) (lf 1008923970718318632)) (node (node (lf 4362346525) (lf 93462246866986) (lf 4362346525) (lf 4362346525)) (lf 1639378441399517228) (lf 783705503086903312) (lf 9298239979323086733370)) (node (node (lf 31339772715033) (lf 7248248888) (lf 31339772715033) (lf 31339772715033)) (lf 114852675792889672658288700) (lf 100059182366744) (lf 122604942622732)) (node (node (lf 12175328519692063694914) (lf 115456506396754) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 3424537) (lf 1116992771199516700) (lf 111058459811914))) (node (node (node (lf 13892968591) (lf 76972793724940) (lf 13892968591) (lf 13892968591)) (lf 53332555816989) (lf 3211625) (lf 1080966172666970156)) (node (node (lf 88858040197222780681601030) (lf 93465468174378) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1657395039200723048) (lf 864770297587662864) (lf 1008923977697722454)) (node (node (lf 35738222026781) (lf 118755041148984) (lf 35738222026781) (lf 35738222026781)) (lf 2105583) (lf 1135007169977434136) (lf 1004421475568648234)) (node (lf 13893198023) (lf 3309867) (lf 963883575726948380) (lf 7248609375))))) (node (node (node (node (node (lf 286725) (lf 14966227052) (lf 286725) (lf 286725)) (lf 1695889) (lf 3309875) (lf 1135024762163740700)) (node (node (lf 1224996691971784716) (lf 972854491232043020) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 15101305051) (lf 3285391) (lf 1080969471201902636)) (node (node (lf 11678310534) (lf 990885382684442666) (lf 11678310534) (lf 11678310534)) (lf 7852679219) (lf 1116971880478507024) (lf 1080983770759037018)) (node (node (lf 68723839311917) (lf 7785480248) (lf 68723839311917) (lf 68723839311917)) (lf 2023663) (lf 1008911876090232856) (lf 14965768248))) (node (node (node (lf 11208302727) (lf 74770817630216) (lf 11208302727) (lf 11208302727)) (lf 14631485651) (lf 3227973) (lf 117653515894824)) (node (node (lf 84628054252200188107210760) (lf 765703200681836582) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1827031) (lf 3187075) (lf 1117015860944044076)) (node (node (lf 59926403964941) (lf 120952453529650) (lf 59926403964941) (lf 59926403964941)) (lf 66528306077753) (lf 9150548910053085855760) (lf 9298239994716249522262)) (node (node (lf 565315) (lf 115456506216508) (lf 565315) (lf 565315)) (lf 17249050849) (lf 1135030259721961496) (lf 111057050353732))) (node (node (node (lf 109960827576454) (lf 74774575808520) (lf 109960827576454) (lf 109960827576454)) (lf 9076798002144061571222) (lf 3539279) (lf 1008911876090232872)) (node (node (lf 86441664369572614215221262) (lf 91266713354278) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 66528037642343) (lf 819734300642705424) (lf 9150666024534118629430)) (node (node (lf 11289920815357025861650) (lf 115455969345586) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 16980598971) (lf 138546786828312) (lf 122604942196748)) (node (node (lf 118211393167559) (lf 120953527566404) (lf 118211393167559) (lf 118211393167559)) (lf 3211529) (lf 13422133276) (lf 1004423676470984774))) (node (node (node (lf 9887580933094851559428) (lf 765688907030675468) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 1794139) (lf 3408225) (lf 1135030259721961512)) (node (node (lf 4362346513) (lf 93463052222506) (lf 4362346513) (lf 4362346513)) (lf 7584210991) (lf 1008885487810871312) (lf 1117002671636545600)) (node (node (lf 66524816023577) (lf 6979878968) (lf 66524816023577) (lf 66524816023577)) (lf 140754468946140) (lf 123151745122328) (lf 122606687125542)) (node (node (lf 14698504331) (lf 7785513064) (lf 14698504331) (lf 14698504331)) (lf 3490077) (lf 963875879145439260) (lf 115455969452114)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7969624018563054534664) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1646737) (lf 3326265) (lf 1080987063388209180)) (node (node (lf 9731940489) (lf 972854491232108556) (lf 9731940489) (lf 9731940489)) (lf 16980353243) (lf 3482023) (lf 123158724870188)) (node (node (lf 57727112241161) (lf 909820591002435626) (lf 57727112241161) (lf 57727112241161)) (lf 1675407239156768882) (lf 7600896307069098344464) (lf 1117015866312949856)) (node (node (lf 516155) (lf 115454224400444) (lf 516155) (lf 516155)) (lf 8658067577) (lf 117661166649368) (lf 118760074313784))) (node (node (node (lf 13355901063) (lf 74771354550280) (lf 13355901063) (lf 13355901063)) (lf 1810649) (lf 3162439) (lf 138546786959400)) (node (node (lf 6107144219) (lf 91267250143270) (lf 6107144219) (lf 6107144219)) (lf 12986944728738600517664) (lf 3441021) (lf 1135043453861691436)) (node (node (lf 11142328850567594819598) (lf 108856349261874) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 113643749955258445950812216) (lf 9298239956233342550032) (lf 9150666047623862812768)) (node (node (lf 21743837250) (lf 120953259130940) (lf 21743837250) (lf 21743837250)) (lf 17249018049) (lf 2953117724) (lf 122610042732612))) (node (node (node (lf 2885787659) (lf 990866692597579784) (lf 2885787659) (lf 2885787659)) (lf 66526963769431) (lf 3293523) (lf 123158724870184)) (node (node (lf 1269911) (lf 972868785957175334) (lf 1269911) (lf 1269911)) (lf 1621361843598311464) (lf 981863889643962384) (lf 1008916280176803898)) (node (node (lf 104465886920854) (lf 7785480242) (lf 104465886920854) (lf 104465886920854)) (lf 70926889558125) (lf 13422100504) (lf 1004413776973873164)) (node (node (lf 117661167575174) (lf 7785513028) (lf 117661167575174) (lf 117661167575174)) (lf 3326221) (lf 123151745122332) (lf 122608835002438))) (node (node (node (lf 1140973579) (lf 76969572450316) (lf 1140973579) (lf 1140973579)) (lf 120410684874907) (lf 3514795) (lf 109962840096812)) (node (node (lf 15101075617) (lf 93465468141610) (lf 15101075617) (lf 15101075617)) (lf 1974385) (lf 79167790317584) (lf 9298167925027583557696)) (node (node (lf 94905178124558541550665754) (lf 990900775847247928) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1056879) (lf 109962840096792) (lf 105014501376038)) (node (lf 1810573) (lf 3490079) (lf 1135012667535654940) (lf 122610042863704)))) (node (node (node (node (lf 4630585349) (lf 7969741112153366380552) (lf 4630585349) (lf 4630585349)) (lf 16175079625) (lf 3350935) (lf 1135039055815114780)) (node (node (lf 3691192343) (lf 972854492306014220) (lf 3691192343) (lf 3691192343)) (lf 2072797) (lf 3277173) (lf 1117005965339246636)) (node (node (lf 90068884478223274941366282) (lf 972870985248866346) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8121147507) (lf 8265006115321614434320) (lf 1135043458961997944)) (node (node (lf 1564859) (lf 7248314428) (lf 1564859) (lf 1564859)) (lf 8658034801) (lf 138551887888408) (lf 14966161464))) (node (node (node (lf 22541666164743) (lf 74773770469384) (lf 22541666164743) (lf 22541666164743)) (lf 65426781003847) (lf 3195211) (lf 109963377033256)) (node (node (lf 14698373275) (lf 91266713321510) (lf 14698373275) (lf 14698373275)) (lf 15101272225) (lf 3506559) (lf 1117002670428586030)) (node (node (lf 8781505959233624260750) (lf 7248248882) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 140754200477912) (lf 100059182235672) (lf 14966227007)) (node (node (lf 178125514752004) (lf 7785480252) (lf 178125514752004) (lf 178125514752004)) (lf 3187075) (lf 113254932480028) (lf 14966128708))) (node (node (node (lf 9597722763) (lf 747674507715854348) (lf 9597722763) (lf 9597722763)) (lf 1549304248956297302) (lf 3359067) (lf 1008919572671741992)) (node (node (lf 1318945) (lf 91266713714726) (lf 1318945) (lf 1318945)) (lf 68727060930605) (lf 1134986279256260624) (lf 9298140900131284402234)) (node (node (lf 35737953558569) (lf 118753161871416) (lf 35737953558569) (lf 35737953558569)) (lf 68727329235005) (lf 131948911853592) (lf 990868890211549196)) (node (node (lf 14564270217) (lf 990902976481296458) (lf 14564270217) (lf 14564270217)) (lf 3457297) (lf 963865983540641820) (lf 1004421477716131914))) (node (node (node (lf 5301985295) (lf 76969840934924) (lf 5301985295) (lf 5301985295)) (lf 9224371956933029609626) (lf 3260771) (lf 1116992771199516716)) (node (node (lf 417827) (lf 909820588183748650) (lf 417827) (lf 417827)) (lf 13577380161132323242088) (lf 1080943082922639376) (lf 1080977173689270350)) (node (node (lf 137451705688218) (lf 990910671452045368) (lf 137451705688218) (lf 137451705688218)) (lf 115457138689183988937637950) (lf 1008906378532012056) (lf 93464864260138)) (node (lf 43435743043599) (lf 3326247) (lf 131954818023452) (lf 122610311299164)))) (node (node (node (node (lf 4764803079) (lf 765686707470549000) (lf 4764803079) (lf 4764803079)) (lf 12470512453668972421186) (lf 3522881) (lf 102258474057768)) (node (node (lf 117659959222406) (lf 76973599424524) (lf 117659959222406) (lf 117659959222406)) (lf 778327) (lf 3375481) (lf 1008926169741606956)) (node (node (lf 11678343306) (lf 93466273873962) (lf 11678343306) (lf 11678343306)) (lf 16712130743) (lf 1117002668415320080) (lf 9298239990318203011150)) (node (node (lf 96718788228421268288241696) (lf 108858631045180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 8657969217) (lf 1080983764853276696) (lf 14966161468))) (node (node (node (lf 22541666230281) (lf 972852292208787464) (lf 22541666230281) (lf 22541666230281)) (lf 119311441748167) (lf 3342667) (lf 109963645501480)) (node (node (lf 85837127663781805736280076) (lf 945847186716327974) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 13060808272824844697634) (lf 1117010363385823267) (lf 1008916279908368438)) (node (node (lf 16107700398) (lf 7248314418) (lf 16107700398) (lf 16107700398)) (lf 8389615707) (lf 119852807454744) (lf 74773770788872)) (node (node (lf 12027664488512300269574) (lf 111058459639876) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 3285391) (lf 138546786926620) (lf 14966227012))) (node (node (node (lf 13624369291) (lf 747674510937079820) (lf 13624369291) (lf 13624369291)) (lf 15101272265) (lf 3244381) (lf 1117010363385823272)) (node (node (lf 6509830173) (lf 93462515302442) (lf 6509830173) (lf 6509830173)) (lf 1639378441600868396) (lf 837748699420655632) (lf 9298276008120105762874)) (node (node (lf 66524279136297) (lf 7785119800) (lf 66524279136297) (lf 66524279136297)) (lf 114852675792889672121417788) (lf 105557411594264) (lf 76973599350796)) (node (node (lf 12175256455500754599946) (lf 118754504409176) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3490073) (lf 109963645501468) (lf 122609103437898))) (node (node (node (lf 1187857) (lf 76973062160396) (lf 1187857) (lf 1187857)) (lf 68725718605853) (lf 3260777) (lf 1116994970222805036)) (node (node (lf 88859811084653856798556166) (lf 93466273480746) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1657395039200706664) (lf 109960826814480) (lf 1080981571735781462)) (node (node (lf 33539064438813) (lf 120953259130936) (lf 33539064438813) (lf 33539064438813)) (lf 2105567) (lf 109963645501464) (lf 1004423674591936554)) (node (lf 8781650092016033906830) (lf 3359023) (lf 1117005965339246620) (lf 14966161512))))))
set_option maxRecDepth 524288 in
private def p14668 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x54e0cc815284870a9c1214245854e09120d2c19503490ae615182b884eb0a9413a4273854a09ca13bc2a504ed0f7e15383de886f066421b49f9814a219e23483dd89460f72204c4a308111aee18881b10856126233fc0270062076203dc03103a101e603d8079002518d614d83a1056115c62b886350a9e056431b463582c6219a2b8c5850d760574322454d815a02f21f4c0df08e202f421083e8856b0a6c15a44a1894612822a5c5710c6a15340ad854a8c6b059c0b086348ae305a40af81650ae1160e2a2858302fe15aa31dc37b07060d822bdc63b0af517b633f85ed0bc205ec2e946cd8b2a00fc28f467f8d9a1a240be867e82ef065c0bb46bd804e011231dc6bd02c6056431d46bd8c92057435e458b82ba17722bdc57b0ab2055c2c5414581ee0512366c17f030a1b324fac2d301ea049414248678ae6055c2c243c988c60f221ffc86707fd27ae039812e82f3065c0bc49c5832e0d1c0bc49bf80c204824ddc0f5009e04624bec9eb03b125de12982510e1d25c62a284d500ca15aa0dbc019036d25b607a8055023110ae231842a92c706541d980ef03490d9e1d48366924b0b9c0c980730259232e17382d705f5067e1ca819e91270a6c1ce82b28f1f0d5416e4405894e10120dac1b508490ee60c683b88367005c0d944a9896a0ffa241c46707c712b41f143b786360eda240c39d05360b940fd82fd10ce110223ec0c3010d11b6057826c886b0b9c17e43f385ce03ec09743f1853603ac1dc82b3078f10741dfc46f08d90ee607581a2876f064407d82e7025e03140a6433d868602cc0b74285857e0a1416e4267858a008c0e141b589520f1a00dc979003620cc1df81b512e206ac4b2897b0366108c21283b707720fc423983c708fa0cf41f988b5086a120c4b682c10902099a241c03113d5120607b8924886b258c4be43f381e60b0c087801d01fe010444982cc867b006c4198965077e06d44b881ab12f606cc21183b708e625f43c78925086e03dc183826705820b0c4b689ed11690ce619e837b06710efe00b8964836b06d40d38964836b25940f58977036a10a41df849712fa25ec1a9896306250eee1a982dc83ab26f4211401b92fa258c4bd801b009a25940d381af0846109c1db83bb08e610d41e6897100c20174475887b01ea0b4c00c812700d20afc03f82c107e607544b641af834e06ba21ac2d1003625940d3804d002225f421a847303c207cc240896d05820afc21780f511d6255c1aa805b05ba04a443d448183aa0732217c1a709060eec21381ae850b1204253847284cf06ac16882be81730d4c189408d85a6049c16d401b8026006c4b2801910f60234036401b919623ac00d887b011a0c3a00dc027116a2594014896d058206a400d81b308460edc21781c103e625ec0d984270776117c079897d13760b444b881e904ce255c1aa81eb12ee02e414249bb8366108c1db8473057e258e1838924919725944bd82d3005225b40d4897d12ae04941aa88bb83660b74453c427112b12742414893825601fc448c2ef028121ce1df84970625129621181b6886f0c8404e81528093024c024440f886a129c21143f392f60b4c4b281a712fa06cc21383f3077625c424182dd06a607ac4bb43f388460edc21a804d05aa07840f984270776120c4be897b05ba0b6c1a982ef12ee0a4410d43df8642027412343c181320c64053833106d70f7c23784a4861f016c036402d805a042201dc2d105b90016003800507e500e602d8131023d000603f8075007200ec0398001061e0dac00b89cf12d20c9c1e082c311760b3c1fbc40f07e10dae00b89ca861f005c00a8892800301cc01d803900ea01fc000830e86d30aa417681fe80070da41bc836a8003000c00043f3860e0512001c0170012000c1fb81ed137e0b440f0843707720fcc45d83c087ef005c1e0800900060b0c45d83f107e60edc1dc847b086e0b3c19381ed13f6258a000c001002e27321e2c3c507ed10ce1fa80fd88c610ca000c0170012000c0f681ef12ce26ec4e282d103c20d4c21a8437076e0ee424083f305b20bbc00089f91196242409881408003001c00080fd029624f2187c073061d219e25a848890b7129c21a430f807600e400b8015000e001444a889113ea21e442d832710e60c1c4418355061e12541db8405114e0514433814913fb04c40824895802e005444a49bd876e10ba45dc00700020b0c07f48a7800e00144ff443d885e103e253847a87f3129c1fc43c1802e01b4008805b00ba002400183c1119a242c4de89cf12d2042416a8a0303c10ff61e2840e8783281c45d83c1114e27f44738a0512190f0600480070006049408b83f907fa0edc1e08481087a0b740f08355137d22ee45d8998940f0b4c168890291770024001898d1176254c0f08a058212280e193843502920edc205816a889b0efc2264a01877211f24ffc16d060e051a4fcc0170012000c4e589bb05a607bc0f089c5086a26541ac83b7024a27e24fec0090006240c0f082d1121527ee16881e093eb005c00a887910e627d4193889493f3120416e49f5800e00040a5816b13ea03f24fbc4a707e1224600b8015112127d61f884a708150fee24e83fa93e70b0c16749f1811627be23583d7891e0f5a04dc09b002527b60188108834306340d049eb839e08040e841b1834e06c24f4c0eb033d) (q (ReplayFast.packedGroup 6 0x7824ddc2d3024e26ea36dc34706c51b5e04a83090445051e00681468bc71b5c36d827d0bc52a2e23b8484878b0f142164a8985a60b6a543c1b1114e0b6a4b6c2d305ba060c4b643ed864e0c420dac2d30775065e54381968083005c0d881b500810f2e07e83ec8087044400b842d084a0f2c500804302c20b3a543c199033604121c5c09507690e061c0838b06692a16027806895070b4c1f74a8185aa07823b8c0a1008506f616081bc8edf015416a81e28ecb10ac0d8476386aa1aba0cbc7650ee21d8c1c0838b0ede0cd41938197032a17b253fc04f00d529f6160801f032129ee16082ce94f30c2404a822094bb11dc188423b84a608ea513c0e7144d0d7e1a0835e944329740ec434980ee07e2052c0e5014a0f7423482b4816f02dc1a4827486bb0e4c1ae41a39442068a0b7c0ad068205ba53bc39304f6070a502c3ad140928ee0748a3a94eb03a415a4a3d8316045451e423b81320c6411d4a7385ca0bea241c0df015e09f424182b082e3037c0b84a5582c229520a6c161012e0c6c0a64a7194e2261419489e694e30c94195898892ef16444bb86fc94df1734351827d0ba9173613d82810b9928361648a0c946b039451a4a6d84f6151a52cc0e5014d163e52c870104aa163a52cc24f04a2165252ac09714930e6407282551469287e52a81b088fb03ac50f426d868609b20b8c0ad068609f40b88a59017d11d623a8a48886b0b9c03983e107ca12a41eb848708690f6606d83d907ce11f2535c07501b6290652089ef010d29a61f58086848f089412344b38536094404c84b30569299e00e810094cb037c5204a63867e0d7a530ca59017922ee04e824886bb0ac445d835c91970e4c4654a5f818a02220f3c1e7016a09da52ec0330111296e503808894b30f9c2094a57879e10b252ac2cf14a728042124a5191760ac2525c1851495293e4f78a42949b038401f80889497068405f83e7083928ee03a808687ff02b451d43f385ce0fcc1ff82fa9477060c51d43eb87ae0faa524c48905f5219e254812c81530ad443380a8881f103c0d8492585ce01cc232846b09520f5c24389251492021a0fcc2e903f104b6174812c9493049c17d4a47883a0efc15a4a1d83122872522ca07010d28a60c18a28948701cc0434a4185020e4c0e14a3f88d6121c1eb8465095201cc1738435886a118c0878088945706245154a3d815a28ee1a0817088f30e540d0835f08f210621bbc44506ed28e607584b6946f284417d4a35856a219c0534a3393de0ad2518c4a907a128be03b81fa894f0b5c2534a2d8502286a515c0dd050212da50dc0df00ca224c50d846b01860f5c0434a29815a0a041f44a1985ca2862513c1a11442021a059c0b3068605c24f8c0bf13e2021a136c0b304d9232e46581c2943b0e540d04a1b81be286a507ca1d03f10dbe1a083f105ce045424484a90822283c09642ff83ca02dc1a4827685f30bfc1b782f8944b0374511c39f034128861ec841c943f0e840d04a1d83b607c250dc8930907120c05f44b7874212da50cc07503f1285e1eb8088942b02b405f4493883e124a509c0c50145284650482b4941f030c0b84a0d85ca0bf2505c1c314130efc2484a0788820f42502c2910571280e049804a93ff0ba409743db87b60bf24fdc0bf011627c61eb83e493d7113421449e9867e09aa465c35f117711e4233457b9126152e4f78088896f068420e83bf038512d621583ec89670f0c23244ad807e0194045447d88fa02fa255c9f11125031e0638376894f021c17d83db87b6124a251c06d093b00440224497838e0922247c075011112361c9846f85020ac220ac41508e111b60d388ba876f057c1db43c184a60f021f8c391119506360c683f088c7064c4f5445b8a9615ea0cfc18d033d06ce0d381b286cb0a7423642b387460d920d1c18d034504b60c9812c823303d408c411b81ea046a08bc0f5022d070e14d82b2837b06a40de41918352070a0a6c19102990406079810081ff03cc07f410381e6040a097c193025d07860d581e0828f03dc0a34421831a27a2110c1ad044106fe0d481be838306a40e041c58352071210fc1ad043d09b614e826c83f30a840fc441f8842107a20ac4210829100e210840287b710841ed40c788de031a1f3c46f07cd11162378444882f11bc22d43d988de0f62007c417001d0f3e20b83ce8797105c1e5444f88c6113a243c48f0919114e251845288f312b42554459895a116223ac4b508e90f0e25a83c288af12d422b4451896a1142220c4b50881104625a841088ef121c24b4461890e118222ac48708a9117e24e845e8873127421c43cd893a0f321f7c4a707dd0ed625383b48893129c2244377896e0dda23ac4b306ed0afe23b82be88e711d415f43ef88e60afa1f6c479057d031e1f780c687d70fb406343c387d6031a007c3c3001d0ef61de800e876b0ed4007416f831e05ba0b8c18f02e109ae14e826a84770a7c11d423d853e08f20fdc2a103f5077e0d581de83c706ac0f141dd83560772111c1ad04450ac614d82b0855b0a6c15642af85360aba31ac0eb0c69224e074889287730e841dc496d85aa25b219ec18f0679099e0d48266826f066c09b41ff855207fa138c2a504e105460cc815082ab06640aa4175832e05d20b9c19702e5092e153824a84930a9c1244247854e091a0a7c199029d) (ReplayFast.packedGroup 6 0xc5e1078694808f0044023430d860e1aea166c2cd03610bc60d983c501fd0b2e0d384a4857703dc1de42a984c22812054c0e501510a9e07284b2854b036c25642a383020dba024c27d00910a660c58a2c850b03a425b4117824e045a11bc185144905be0c1816e846b037450e41b7834e06da110c3a10841045e02782d3022d07e619088ba805700ac06a41f788be112a0c6c0df0742292a079c3a10319034e03a82e503f5034607783b3057102e61d1833280d3098c19c4049815e037c05f4027804e012202dc451093d00e602d811e800f00e40f78039000e02e43ae822d0ea606b43a380690e8603cc161810d0ec20c9c54a8a9108f60fbc03382d10e8a08dc3a740698e8e08b43a9827901720dfc15182a707120aa403d874b066a1d841938069045e1d5411a87010e4a197c0ec81110126149c066c0e9095501a63b08a9501720c9c15482a700f61d2c160822d0ea606b4153822f0eaa08d416584bf08f626f4224822107dd019e07a8a8280730e141bf83610072019c40387fb06b21e82033c06706a60d5c3cf40678ff20d543ce4039800e02e41bf8389066a019c3ac87f90ff61e4c19386af00d200e43bf81250f3901a63c980d3071205543b686c902961e0a033c37f07120cd405c80d1019a0dfc0d282a500ce01a4306872d0dd606140fc878680d3019c066837f034a07dc3cb8787024a01a43ba41f7854607dc13e86ef0e6606140fcc3270f4107de2f7861902ca16fa068c2a3054a1d843a383270e661cb413e861880d30244187406785460a9403485d4800f034400381eb046e07dc0fc877900321dfc0d8842908ee019c3c0822786a60c32033c2270ef60c1403341f9817208dc11381f900cf019c3fd41f985a603d40fc81a7058e1e143f18305096a06da0fcc2d3024e03d43d6876703f21eca0fbc0b9046e0aec11581f70ef21eb43b387b30f7e03d409382d303f306b41a98305050907de11b81db03ee1e04193877483ef0d2c3fd82d3024e013c00c82a305320a94154846d03ee06c41a8834d062e108c216842707f20f3c44a89bb022e29fc54282db031e09fc140807305e21c741bb81f88697049c00c822b058e1f8c18281f6857708dc05c82bb064a1df43d787ed058f069c0da88a7036d0aee3f980b906561e4c11b806683ef0b4c07a81a70362108c21383ef112a0b1c16d40678f7e1e0400c81b1024e0b4c216846d079e019c53f40d181a200643dd40d1817203440d887ba825b0d5c2f140d1885211dc11387e901a2201c182831081a3201c1938796818f10b41e78a8480d31aa413e86a280cf0a8c152827f0b9a1a7a010c1b114ae01aa003c2bb00ce001c05c80d1045a07dc0d8802108521f4c3ef8477060a0fb43c640218576019c06882d100a204b40fb8007017209e414c81b1084610b4213885b079e225454681e300d201ac16d82dd00ea036c05782f105e60d2c19f808907a20f4c220845707c607ec13580bd05820d5439b80c7004107de05c838506fe0e243df878b066a0c9c1b187630f3104b615d8067017207dc09680b906fe0e243df878b066a0444193862c825b02e403382bb01a20b440288033000e09e415182a9036611b4211842d084e0fe44fb885b079e225454681e300d201ac16d80af00fe020c04082ef05e208bc10d81d9037207ec221844707c6100c05e835512da1dcc09680ff8586007408780fe83ef1da43d481b3084a28043c68111059e0cac11787d680130d544fa400780321ea400c80d105a2002400380b9045a1d9c3d687bf060a0a141aa879881a31e5c05c837f0712201c19a8327070a0dfc06680d10f3e06940fb406781720e141bf80cd01a20e24033879f100e1e5c19a81a5064e07de0bb85ec80cf04a405c82bb00ce08b43cc879b0f421e1c0d8830503230c9c2eb406780321eec0948798804300640d8842310b62a340fb842d079e26f402882a705320644033801f0042142c06d83eb01111f0e2fc827d0e1d1da615382a905860b043b4807b0f851ede0eb8a028577018c0f84221857a0aec11047a580ea03a451980888ecf0a9c15482c305821d9c03d87a4877b06ac2f3809507791dce15382a90ee601ec3e74227854e0a941134795860e0c9435d4785854e0aa416182c10eda01ec3e3460784c6086a2f3c2690dad14fe01182c5038102e605c87b6877b11341de40b9900614fc3f7822b0fca0c1411787f7035e10a423b80b90ffd14fe40181af085211dc3ca83290a7d175e52e84288b4305a41e0423990e610a20dac127036908de15282a903eb01840f440c7847208dc0fb81f5018d1676008806c8a7f0c4418387848a2b14fc28a859d0502168228ac27d04fe169a285c60700d60b5c302406785a2069c0db842310b601440f18a8d084e225421683cf00320a9c177821514da0b640938129153628e428580670bce03a403a813b14ee175c43384648a17037c0328a770a2a119409d84a90a162a7603b812c95370a8c153860300ca149217eca0905f92a6603f821a952f024c0224a95854e0a9418282270ea511fe23b847e9527024c35e4a91854e0aa453d874b00f627cc3a14a87892a1264202842b000a06c2536c2d1150d294e01881ce8a7f14fc5368540859b294c166444f804603fa203c44f080d0886110800b03212a3e1a2827085bf0d2c16f406980a201a2546c05105a2))) (q (ReplayFast.packedGroup 6 0x1d12015c02f00551e060328a268af711c420f834887df061451c419f815e27a41f7819e879703a42bd41c1879607023bfc28704b20ae4065824681fb03f42c7477d857a0eea19bc25d066d063613e818c86bf037c1af40438216010a147c345051d0fce1d083f286bf0e4c1af446f81b211ba1b2c27d06c91dee06581a48ef304ac4484775852e000a1edc39d05ca0f6c51d41a380ea068a217c163085d03ae17280eb073d12b606c828109591d861c1837b0ec205da3b2c0170296163c3b283f48ee70c1c54383108173098c1c180b880b7094c02d823c8ee31c442fa827f0e09145e14080f281bb037c06e80db0a2d08a604e8321045207e221ec43d14f50b7607482dc8bdf03a42a540e7872617bc073454d83061532153c075054d05d60b9817501920de40d243ad875a0ae23b6c46503850ed606e80af0179078618f8150837702540d8842310b611241da81e1037629e23b4c85d0252230216dc12705b6229c0d9476784d21dba2c7c2c50b1d1d8e07480868ec303240d2434d85ca0d323aec06514d516861cb82c90b411d6617285ec8eab28a45324753822a28ec5188a9c86d301f41b447518502037c46546db87460cd21dec255012e058452c435186a2277a184c3af061109d61de8568849f093c13a455787521b6a22cc2550aad0b3600c814785860b3208cc16d028e04620e1c0df04fa070a120c0e908b1002e183800a823f188c27f803f0ac1030600e810b0ee10186030811e817f02b40c180be811709040e84085810a0304045460780ea296c069447b80ea1202231c10b021e0cc21a3c34706cd103e3038892867726e409388fe811303ec03982e708c628c40444309863e0cea16ec39d124a0ee20cac0950611035604f80d4806307e4018815483230c7c0a9413f832a066c09ec13f042a04f20a2c2d305b904060c881ae80170b0c0a5810d059e11ec4fb84050202002c0a24223860a088a1aec28101be0d7217bc35b06e60bda05ac0b50025014600c840f00a11c8e150829d053e0a6c39181c70e3911760ee845d05050b2e0de89bd05950146150829d00a11d3e1168750843f0c1414e829f043d07de14e829f060a0a0c0fb821e85070a7414d828283bf0a7414f830503be06c2141c3530505077e4f5821e83bb0a8414e82d103b906f6150829f0379014602881de88bb216c22e40b1937a29f2029c3f900a6046405883b486130c240a241e385a2078a021c2c3003a108c02189f714cd04be03b812e8333066418f838c8b43038401f85a08e970c7419a47478b6a00fc29d474581b6062c03280be81cf039c0c381a08cbb01dc4ff445f8742117a2f7c41d077e29d222fc0eb0bdd068e07381a284a70c641298330885f039c01f81a38346022211ec09904a608f21dcc39d14e90d260b383b885d3084c0a1429393b2279413489dc825f0ba41a4842f025d092e149824a885f111420043f3873a0e4c378438985d228ba0aac32102a90e160c983f282fb05f41b5426784ce0e141c442b187320ac216cc42f05b1031e06381b084eb199432e82530aa9033e06782748207117c21340238046040a3a1c6290a920954316455982ca16922a9c39d14160bea221c6450ca6059c2a7424f88861564127855288870954221473785a20b4c474472590460434409462190220434404415b8c4218b40ad861c8e0318842a481670c591bae3658851021a2062365c1110216235a249c82d1162043c4ad439f9446124c1cf405580aa2a02351c16502be19c234ec01706191a6600b86ba8cbf0c14189464d8ca6193c127864c897f22d44bc810f10650bf6329864f04aa153a0bdc17b0bca1a0c0bf86ca81c7038c25f417d873a0bf20bdc17b030a05f433d417b8b8e05ec2ef4635873a039451b44bf8a7212fa306c2490a15181e50482f88bdf291c1dc45ed873a28da1e3c0eb07420ad41e3847c86fb0df41c38334873f0e7c17d45d78d1e09542b040e38a72038c06e8540867f0cfc057827f04d51056532841507fd173613c81f08b1f008c080446f871e0954237456584b60f7a144c28906c112d625a8176838b008c0e2435f85020d7a053c0e5014d14e607580df01ca14e2293c1f90a17163c4bb44bf8b0e03642f444b780b2015c06a44b5819e054a199c37d070e098c19944b3852e0d8211dc21d047512b60b78183015a2982255c5d103121ab204dc09b04911146072809708a10d7e528835e894b0e4c51a449f8312173a22cc399056911464fc82ae889f00fc52a444b81ca038427a4447873219a21a6c2c90699110e128865e885b032413a43eb87d61c32110c281031208821a6c0e506990bd61cb82f4884b025c51a442181be10660bf8a14847b0c6411e436b873a0ad21a6c39d069a0ad2197c35906aa260a0e2c2c50389029e12a8399014e0dac1974155813a0552201c2c5089d0e161c28266855b0efc22282ad056a09e40608a0e833f03740c4819e87df116420c40d185220342125c25901a108a6132822904950a3e1478360806300c408343eb84aa1c4a1e7c28b0463089411843bd84aa1a921d9c39901ca095415a43898ace093c2b2438584aa094c34c42678ad61a9c128869c81fb0fd407e826686ff05840b4861c86ef187431681610a91088631a83c704410dbe130860686a30c9c4f042f585ea0cc4250848a869b11ac1a5c48705e9) (q (ReplayFast.packedGroup 6 0xb619c802d01ae116417e850b0fda04ec3b8802d042a04fc06b833908b2142c3f6813b019604c40e440cb8b3a032c08440d7867200b410a80d708b20bf4285830302aa116c263816902ba1b1c36244c7805e25c222dc33908b2035c17e880306051166106802c86071ffc122c6210222042c42f40d7867200b4106850b005a0ce40aa83030602083417e8215040a0f3c0f7830f00da016402b813702e61dd409e81a501ae116412286c70db1091628a82450b061a2222cc6990ff50926266853b0b2216345358596826304c44fe813d02a60472122c1f902be15dc26385750afa1fe429b41f98aaa130c299855b0eba15420a8c11d0ec204f2065c0f10f2d00f63858966805f057c2b9402d805a0ce401e81550a1605440a781d906f6032c01781a50fdd00f60168339086e18ec285402d88b200b4124803d06721dd42bc81f904aa05742ee86c905ae062c3df41f98b5229c43df8545031616b2016c9ed08b2092401e83390af2116c0ec850b0d8e091401681f9045a089430685a90a2a1d84538858313611b1e12a815d0d8516a616b87d302be16b22bcc57904aa057436345798b52057c2bc47f980ea1e1234ec87912a604a44b445598b260b242ca403d90061a743fc85590d32116401e87fa8d331fe409286988ff723bc40e810f114500f619c803d08b21fe434c87fb024a16542c982c911dd1a7643e8881101621e443783250d39200e3fc81290d311ffe43e880b021e215a0e4c7bb039221fa3fdc67f02121e5621b897c8b4b164c16b85968ab31dd43fd424988b20ce43ca85590db216941248a708db305a4050815d0d8a054c36c861102fe211c41e8773104d1e5619c8459007a168c2d282c9130a09263ba8248807b11643ba86990ff204943ca81290ff6202c43e8879110200f443747fb80720c3c09c820f0be51e5640e88ef11ce23cc46e803d807a1e523fcc95312be20b43cc869d12411a66538883912d21a644c4463b8cfe25f215fc429064a0afa124c5a305ae169a0fcc1f9048a00b4116863b04911a6634c87f7860e24a23f9c2d70e2111663ba83390fee1fcc22c839d049e0bf42ad82d70ff2076422081c7091229cc2a847f78fe60ce422c8255049e0bf43b6c39d0fee0f3c22085bd0eda19823f9c6630aaa0ce417e820f08961fca3cfc567007e140a104c50704aa13120e8c79f110100c609c8209006207423fcc20f03b2130c10081b901a615423fbc20f03b213e410081b901a619623f9c5b9041e076427a82010372019432b80d300ea291222cc4590cd11fbe1048142848b0f7c4f6802d04891fb601881048bdb0b9c2f646398c720b5c31e47d38af20b5c2be467781da0ebc0d242178432085c0a1437f86fe057433b478782ba1b223c0c35713c51cc6311869305921a42380c199021111e61b984788ddb1f4c34144ad8a9e193c2da8655095a18fa053c1630c55025e18d8097014d1b5e34b87870d4d18d6173863488871dc4221427584ea1aaa323c1850f0112361cb87308117037c246402f805e022a16dc2d305b5014e07a8052880f0e5c506416582ca1c020cac6d7080e06522acc6470ab2058c0b486ec8c8f191c33281670aa91836126860c8fd316d432a81890c891a2634489ae8d0b1adc07d86c2856309f4158435f83060d7a110c5c70d2a1a3c1108682893f127c34247df8d1e117c341455f8fbe157a3f2c1b907111f8e0b1845e893f127c35447df8ada062429a47d38d2a06242e346a38d12210c08588c48d130444086881482af1a8c34481570ced05960b2868902c615aa0b2c16502d2157a2ebc5d70d251dc63e9858502ca1652385c8b3021e20ba2bdc7710af617ec13e870a84e7195432782810b6902d605a8272884b0e4c21247d7824e23f20e4c865024a21da009c1c900251f4e0b481630dcd0b661a982d88f9f007c00e88bc8b0f207c093880c8ab315642c347c78c8a117c32747c38252049443547bf918e211408789b48f771eec094812311e11eee4ae812711c91ece475897b024e21ea3d7c0e109cd13c60b4816109e10cc61cb83308e630e641c78730813f004404f47ad912e0c9c44d46db863e1b6a293c24d0a4d1ea606f80db09e9035615b825901a910f6193843c86a329c41a847a1852e07c23cfc87b064a21f23cec39707321c323ccc7990f3a26dc19489a88f3b0c9c19589ac8f370c9c4cc479992be256c192895680170c9c005436386c60e0c36d405980b201b20d5c1a90356266a239c47311151e5e04e847f00250d8e1d183628f270e0c1bc83348be71e4c2f985e48f27061c0c285fa8be7062c3744473864e223215fc45504ad003616881ab04d20c1423982bf08721134006457b850209ec2f943e98af60eca158c0df04aa0ac405783e88f1b089414580b680f301e409b478b8262018225bc31f06690d761a0818306b900ae03a80e907ae2882003c0070055035600380d488ff001c25b4199800e06621c6c00707190b3e188847f059d1e1e03a83ca80cf0c14033477b82960652381c14b0ee5088e38884b50b2d078e3e18708801b078c0068222896b094438144a7808606ca24ac07505ca129a0a9c761096a054c1bc877a83230ebc3bd819082330c1c1aa82d3062612541fc8405023110f653e8111087908e61a9823903611e160328a40833f09fc0cf40fd812e026407e478387c6) (ReplayFast.packedGroup 6 0x476155811c837706a40dd424581b627c20e0c1a9038108ce330827d0cc905de0bb86110c3209ec305416582ca14ca110c47310ed05de0bb828104fa1cb2104c79b132907e60e9836883cf039417441d98592103a0e3c10b0ec9067e4f683690209061610e819e82f30c6417a417784121cca0adc0df0569055e3368665050216f20a8c39705f5051e37281338e2a06242fb40d38372034a08ec48d07260e7439a410f85920be2078c0e50eb1039e219858e81af05fc0c586d4819723ec09389b0816302c424f40c986520cac44f40b181621bbc0c585e88163061c0c28612813f03a43c2407b80f6188a040c2d305a223da039c6450caa193c27980e70c4500f61178030805b00b41bb402f8be61bb200ec211003a0eac25b801d070200f4017820d0ae100f600e802f00e6007410a8363038e0bbc106803d0fd2051a039c21507561d2c078809f00d9010e197898906ae260201ec49306fe157c24f807308be00fc33884250d1500be00e8363007a02c40408623003a0d8c1d5803d0162020409d802f019216d432a818b008503260a88334805f007410a8363075600f405880810f260694064813b00c607bc10281ed04ee0c3c0bc81f9059a12b42bd802f0c6d020600e8793042a1a8c37580cb023e02041aa8853021a206a065c6eb019604a412240cb842a07bc187806d02b6079c09286cb0af62132058c069003900f600e83ab0f2608540d280c902760d8c19182ef00d200f43118177023a1eec10281f9059a051a01ec215026e00f4249810f06aa0c5424c842b036e0c0c0f7830f089501862e381830cf500be0a588c2803b02c4030820d0886085409d801d04ca055406583f7098e20243428169005d02c6030820d0266018c030820d042a00c41328155019607bc102800301ae0762039c4fd08be140a030c0b1041a071c17780610f8e00f418181b7084e225409b837f05be0882030c0b100c20724030813b041a0854177815700e5018609d80b1006201840e6c22f03e102c61808215016204f418780788163018c106803104ca08cc0e3821505de04ec01c806d03de073402e83db026e00f40878737035e0b64211883512de02c44bf444b826e1fec249832f024a1a52110c37f04410fde1fb803f005e1b321fbc51f09e213321edc54f0c9e13cc32986310896293c12041658b7a05842d8415b8e4a044408588a8821f261c45c810f1075010e0ad81650b0e049c00a88fd114a23d402181b086ff124c09b81290605056e4da8997108a129c463414792b620b44a988b1002e051a078c0f102b50bc606d84d085d303a406f84c0859b062c0c085b2849305fc36f423d831606042f0420984fe1ca20fcc6330c8613ec32d87530ccd076629d824900ca13320e3c24d00610596441888b10b2129c406415b88fe01b20abc03d0ff606bc2138895151204de41c88b7021e261209ac15702b504ce09b8622810315b4317815d0cf101ee27980650b69010632882d70ca900c6018804105d203440184041842200c619c801d808204d400e803102ca050c107807a80630074018862d0c46083c09a801d0c561524314804109de0ee4234846508a611040ec81b9047a034c31381c70c4900c60208135003a00c409b807b8e6225e2018c041026619fc0ec8109006204d400e807b010208240fc897c841313140b48506810315a40b486aa80f7006c020c339003a04d43a185d703b2083c13385d7038e06e413a804103f2082441b879f007e01ec2b18081090107e60dc81c703f20b240b4856708f6158a104c2c903f315ac34b803f01c2181a09ac339026a00740fc8165003507e609a8215003a04ec106811f106601cc09bc56102d21a4a039c11f0c521524277844b0c5a186c1d980730a9504d619c801d041a175a03dc5670ad213141ed856280830824281402d86fe15ac0af855c803b0ce4016807b08b604dc03f802d00f604d400e84bf005a01ec09a813700fe00743b481f905e2129c1fb401d9066259445a801d008104de016807b059a0504095845b005a04dc22c84bf93be212c4e084a711a111660fc876905e203fc1fa842b03660fde447812913210bc64078129107d07e644b8129135104de419897912ca0bc445a4135826604c422c87b3022215dc2a841338a6e12fa03dc091059a050403d8137026604d4166821b03da07fc4f6843714a504de03d82cd02820c3c166806d00ae04dc176821a81af05a406b407b83b201ec33f879513d901ee01682cd00f60504095801b03f2277c42588d106a203fc1fb89f283f300b403d81ef00060b34100802d003616740fc897d02aa18e40b086690eda199203dc1d9003614dc4f6801b0a6e0764100843700f514de2ba8555102d01f6176807c859b0ce40168537059a116e098845a8aef225c09389148aeb043408588488aab044408588ce859b14dc016820d08b60bbc1668215088604ec08e81530aaa032e065854e8aab0c0c263c4c702ba05a436142cd906622d44bc887b12ca043c166455193be04444254537805a006c10685370aa1073610a859d040a07322a8c063042a07bc102800301ae09241a8879902d2049413989128a6f0854187445b88b614dc48b8123135514de094812711f1116e4348899024a221a22cc84b101e049c41040d78df21c5c387851f14d617e203ec07d026d032e31b81610ca5)))) (q (q (ReplayFast.packedGroup 6 0x4e40338207042a020403686510b261bdc35a80b587661194254865d153a03ec08a86c102a61b42036c06d09220efc04583b30a75020609c8067042a1e74327870d0d660c0415183850d9e054c35f406d821e0fc4318406b842a1a3c2b086910cde1cc4072833080cf085434785610d2218d4337405d86da0ba202cc091001100ee1d3803a80af096415c404d81be0922023c0e70a7d010e13083ac80770d14144403981c22922012c11502fe05c2006c24d0671002e0a58024801301b42ce805700ba066c004826304ba011c0e7837d0f2607fc1b7801d07561c02004c06d027e066c115822f00b2002412f896300ba015c18781730b3a05ec12f825901aa073c0a4800b135e268449a80ed13490026251806d00ba16740cd822b045e02d40268059061e05cc08480390eea074c004800b132a26d44cf88fd1086268449a89a5010203d400b81ba8017002c0d7842310b6003403380431261003647f89a713461d9c4d9400b9332262c4c78997125a2634178899280130024005803b020203dc03580d7120224144838903001a242a06bc16d023204b44e3406b921a27244e7816d06b2178a01dc1af0076108c02183f9089201ac48889190bce243a035c16d00d6276c4eb8125033101ae16a811b0256041a005c2d9035e01ac211842910b611dc0a7891d13b20a4c3b740098016002416c81af085211dc035814f130e035c48e414f860e0c4c1aa878080d7053c012400980d606040048101804a248c49d832702ed0026080830706aa002419381a4820325ac48680d782da060a035c1af0846112401d804301ae060c035816d1049035e13789750bce25ca035c183094e05b44554043835e10a423b830700860c4a01dc1af084e22540128067128e23844a1812506aa00ea033c1af085211dc182865f00870404021400b801606ac0bb806b035e108c0ca80d7002e1f3c0cf82c1035a06cc012893700ce237a0d9c0f7071506b645f84a712a9067e4ce892f0576266a0cac99f118a210c49a81c712b500e602e830f04ca10dc0cf80390435060e0c181950bc5053e4a2882912922534182814e833f067c10d4109894616740cd801d041a099421b8108834b08f4357419b894600c20cac18306b2273c42a88db094e279a0c1c84f11aa279425389c882bf057c2ad863d02c219b20afc15f0f0e16b20afc16902be15f20a7c0170471010e021895f12b20d4c4ae41458e2e1c4c16b869281ff08542d2856081db09a40ca406b8412254a022c0ed034900e603e8140804b25044a8803910ea009441581b3084e00544958939025201ac4a788e3094e03fa012c093007221d44a8893902521af40228025029e012c4958069005900e6048893912a20c3c4718125094620ac4a08017007103fe09888ae8073253c4a0814503660b4c21188e313ee00e4098812b01fe22ba0a2c46d06b207bc4a5406b809e0fec1e68895137601ac0c1814483330d64001868081370d040c187508027004c04d4151840607d2081c103036103ce17282e70d7102e617383f102a21cca033c1ad00cd022629a83330b9e02e42d780890b8a058c22f80f3049a094413c8a6f0462172a044c5af0b8e066c2e9808909b600fc0cc82010b91066619985cf0332174405c85d50726039403a82e50f4a123c1e5824d04a20f4453785cb0882089418e81fb0372090a044c1390b8216bc0cd85d301120bb426d40898b8e06642e883330b9e039401f80890b86098c184419b8b5e06642e883330b9e039412a82c903361704198c2e702f9066e2d783330b9e066c2e1844f06e1066e05c85d5033217442d782c90666173c072825502d2171c1c9819b00660f042e582eb04b6027419084970b91066e05c85d5033217442d782c90666173c12a81690b8e0e4c0cd84690942094c2e5825b0061066e0cc85d10666173c1dc8370833308342e3419784aa00fc0b484a4817302e42e340e188d6031450b40b980d2174c2d781690666173c1cc80b901ca0ad423484a101c21744164833106ea05f2070c3330b9e01a42e983990172039415a846b07ae16bc0b4821509b600fc52f8a34817316bc19985cf01c2095412885d30b96171c1d180b9063a06641c685c30336065c07d85c086e304e426d43338416171a070c0e10b8d0aa607782a881c3082c07042ed841e171a070c0e10ba60ccc2e340e18b9e171c10784db06e20382175c39d1422101a070c53501c2172417685c105d617441cb83b3147e16ba1b8c0e906ee123c1b8853486ef0f5c23583b30a690dc601f85ae835306a41ce84468353198c1cb8664804300640104009916625844b588e712a606a4162800886d327bc0424357809600c215cc287044a1dfc15c838308590cbe28f80650bf10c8e06d8276862b195432884f30c9601ec2a785b501b209da180c6f500ee1aca17cc7d713690bd637a8a9d0d650bc607b800d85820032177c4ab0d0d0ba61b8832c846708cc2de400b92b224cc46189b3001626ba137c92711da260c08c8980830324fc4e789cb119a002c4b440d7902a211c416800b104d018603080d70bf606042ef406180c21a520f4c2e90c9d017e02f826f03d10ba638682c90e1d0b7e31782810c51092606c82f0847b08f4124861885b326544e6893d121204644e542cd80ca186213dc29b053e0a8438c42778722125208cc1250231) (q (ReplayFast.packedGroup 6 0x1e0c2334081804e19b42de80c10c59009e3168027055602ec0d486690b7a037c040827904661e3412782b508e20d1c20f82370c9103c60328a19140e28ea040c0270b7a0fbc2ab8648804f16f4320862d02fe0204324802709f2083c32940818c820ea41558297010208cc1a28360810316f4316817f017619a450d808109f1009e15580bb050a0f1c23e82790466093420e841b068a111401381e5040203c413840278cd201fc1558659004e086a07cc345051a0d9a05dc21509f216f4316806501be0aac102865914760f4c1f180f90cc208cc05780ba81f30e9414740f1844a1932060c18b01be0a0416b80f106e61d42050c3150c45020609c80b8800b21dc0608871101a0c1c002885911160444050847307da0b3c24d82c107fa2214040816a8183220c43b888d065221c4549870310b1001608580a10652052c0b5840b081a10141e480050181037629c80dd0bd103de1258216802f0a1c00b40f5811a1de408b40d3842a002202ec39101a6128402e832d09620dd41a540d38722122c25782f6819f16ec2db84d90b7203a43ac402b831e02b40154023858a008a048c3690481017e19a831f0209015e1cc803f04aa05a4054404184320102028c1cd006100ee4f783b8800f001c23a402b800e29a2013c0d30055007e10285f0802f015c1bd8379019d001e0138007003e005c3a487b90f6211740f687a6802f00ec00b80088077007c01380070eb61d5c1418461085206ba00bc0170122001c07e4017804e001c02880170075014604887488077024400f80070eb61d5c0818282804f001c00f81ef03d61d6c3a681dd0876113410f874e800f007c02f803b0032077c0d880510852118414180070fa207ac3f040078076007c02f80fb045a00640d8842908c20a0c22a8423137a01443ec829f0536001c3f580f90f21001e00381eb0f8a03dc080873d004e1daa01dc0f5003e017c3d3810701ea1e9c02f80fb003e0a8414f81090f620d4c1418461090a06d43bb80ff02a200ec0f282250e3503fe08981e501fd044e14e829b0e09042607a81eb0f4d041e3d581f703d61ec207ac01f00be0a84546843b08c20a0c3d881db00c60a7414d87a105160a4439586090e3a081410380f50d3d0406150829f038903d616b80650a51017e3dc801f003204043f880f50ff9001e11f81fd039609ec02f82b7000d040600c801f0456077c3f340fb803e0a7c08080fb03a6075c3d187b50e7610f43c44101820e040400f801902120b2c3e5410980a200640d88423085226f423081bd0f8207ac14187c4820f040400c80fb03ae1f2439f81b103aa03da07dc2a1053a0a6c105820101f61c72080c01f00a200640e981b1020210a43fe87db08c20a0c0f587f48203007c0288019036203d421487f10faa118414181eb0fd503fe112827a81fb024c39c40f5853e0a6c07a40f98652095a07ac2bf0361007e402801f01ea1f740fe80f903a6082c39180fb879e09ea07cc01f01ea1f740fe82a1053a0a6c37986f50076084437d86f705ae1a3207ac7bd00a201643af401f8f9a03d44de84230f7a007c0db875e81eb06f4400401f803e1d04047c08f0011007e150829f003e06fc218843901f203d43af40f985420a7c00f81bf137a108c00a81b10f7903d60ee80f481ef0a8414f801f037d03d60f687dc81e7087419f40f185ae154a003c13f000d03b6057818c819f091c11280ce81c3038434840e7852a000a070c0650bed035e12e831d048d0356094878e817304f40338140815702ac48f8123114102d613f841d07ce0ed202ec05d06b502ae092812910d902060a489ec80ef07c410081f4805300a454b406d8e8e1382035c91b02462272033c20f008319dc10982070272019c040806b00821adc37c870f0b2a03cc03b839d01ca0bec1c285ed09220354361406b8c96153c17e80f10c9d010610a879d0102019c09c806b0082081c087848b0922122420484a1088a12a403682c90dea164435982f502d2094c1db8389022a1bf435f81b90d9e08a41a3406d80ce02040878491077e08543ce8139040e01b41d9815b0a75020609c806b040e085432885930dee1c3435a80b50e25019e09c806b040e0244049821500ce19442c986f70e1a1ad438983b308ca12a4070406b8bae01aa033c041040e0244049813900ce02ac35b86f90ca6020409781db0f4102062ca80e50d6e03e434280d7153a10041df844501020daa055c29b0172192c318854f032601dc07283b308ca12a4220865d153a0e24089811501fa18fc1e180ab138902e616480b90d62163417380e504aa05f205cc39d05ca101c2458491091210241df844509520ecc2b783b7071215cc0dc85270559019e1038139042a1bd40f4864f0e1e1644359840702d21e7424584890812128425483b704a6197435f86fd01f20552020c21500ce010434787f30e19010610a8067028a03fc1038091012604e41d9825508ca11ac03584a9090e010405c86f70d6a038632e8a9d01f2035e093830281730b5c20386fa80cf081c09c821500ce1c4c38785950e2e03cc0728553050217e2033c207027208543ce806705fa175c03686f50e1a1acc18080b9070a124435f80d5888a02063f2852680db08543ce82550ade16342c9855900ee12041c281b90a4e15ca033c207042a019c32a86fb0e2a1c441a6859680cf) (ReplayFast.packedGroup 6 0xd8c38486b7002a17e41978024805700840c8802b00ce1644327851b007e17d4025868f00ca034c405402b805617e403384e101d201b429d8039076500ae01083b10056019c02184cd0a3e054c286809b02fe1484158828f0a3100ae033802b049a0d5a015c04300ca037c01083b10056013c2ca824108d60f5c521813b0add013e01f8027076611ac1eb8a43027618c2015c07900ca037c04880850e2e0f5c235802b055d010e03385d70ac21a4c08f8399015100ae14781e28043019c01080dd0a2619142c2803f0056123c052402b804216142f286e307ae11ac53283b30dd21b6c373402180860e6c0108067009e08442fa82050dea01d401540438042014c02183ab0669014e108870e809f084428d4043833a0c7c22183210422027a010c02108be010612680c2804300840ce86db0885008603383a1004228ac155819d018e1384036853b02c6068c00f402180421482015c6470d1d008632a82050df601d42178596802f00ac00180410d2217dc38a818b00421c341c980170e0e120c07080b08083164c01a80210e1a0fac12880fb0dfd00d603381428057019c010870d0a3a03a400b8707052e1c5413c8a7708ce17dc1f180af0e8a0112010c0170e0e17dc05580e70e29005e01080b104061bdc03a80350e2a005c3728147005500d6073802080570e540708a26802f008400b8592804302c403f821b0516008438a870d05fe17dc3aa86d08043008407c86e480430084099870d051a0d14159871307d2164a010c70d078e28e413c802100561c540f28a8f044a1bfc1288592805702c438680e90742068420e83bf14ca17da010ca990161005e2fb80d901de02ac38380170dfe010404c851d01c2029c04383d508a6010c01586d0802b193c2c881690e1d00264ad89b501a2210c03380091116038c00a808b03a626544cf81b70846109c1fc889501ea24d447e81c701ad00564db80d11086019c004888b002a26d4351813111fa0be402782d3132a069c16381b705b60284010846d0846020c01a834f07f2014c05e8435022d038e06880e30d46019c004888b02620be4033811f1085038e03380091116022c4ca822b134a06dc211842707f2101444a80670012222c4da80f5126a23f43bd80d782622312068c7b7132a019c004888b136e006449a87990619022e3cc808a818f193c32282730fd228e205fc215009502ae05580b180ce1472055c04504fe02bc06d874501c20f941eb8087014f01d410186f68087005c14386ff008602dc2c9823b0e25029610286e081430064063409f8a16099400d4081864e009a033c775041e0854033808104261c32033c081041e019c10980a1040e084c05880e3013e0e7c17286f4813f084c371408180ce083c05280ab0102030414083ef042a1b92040c2150102029c2f540818426038c10a820f040e027c16b8080814b019c05280bf041e17ea052c215014a1bc205fc0670426038c05580bf042a0fcc15a8471083e08dc10786e8817f019c0558213041e0934374822307de0f3c2bd40ab862e02245328471083e08d4033820f0d05026e04d8a6508ce0f8c1408421024e1052040c0ab010202240c380eb0be102ae01780eb0df5020614081890101029e10785e50d06030437440a5842a0114107809f0e2902863f9868e813f061c51c82810bed02760e487de8023004454b4097868a0d9a049c04d03ce1eba023c04701562232023c0ab067500b60238663005a13dc3ba866b0b76011403cc281013d011e01680e704160282016c20f0ca1002e04e87b7012605040958033152600a424e802d130e23644e689d5035e108c4fb800b004500b6095833912c6029402282f3008e01e446988b904ce0554016407992c6043400d8013070e1d840908078808f009c2a484ef0c52025c12a87a511a6011c4e840a58672029c05280270656234c4e189d108060fd421581ae814f0024440812912bd02960868009119204a4431409d93ce262454988db021a1edc046c0bb01170ce40134045808a15a404581690c55022e022856901a21a9404e869b0732094404c80a4808b01143ba86ac808b1aac04480a7013a1a6c2b480d10d4a0944072808b05021194233841107c601140b7835d06be02fc1ff830706222a2c0464045813a1a6c2b48251011611a41ee83af013219f40a980450cea1414315815d007e2962053c09d0d3615a406886a504a21a1c053845e813b02742b440d184161a4204ec08901ee1ab4068868705de027433a81590a2e1a9407e80b50469027607b86ad011203443438235083a105c04e80ff0d56097406b80f281ff03dc356808901a21a1c11a841d077e11bc0b386a504b2005c1ef81850d4103f600b86a081e70f7c07986a081a303f412c80d081fb03dc35686a5011203ec355846f08d2128420483dd04ea0e4c21b8675029a0c6c1de84630c5503ee18e83af066d03de07b83a30e9503de07d86a501ee1a4207dc6ab011203ec33a83b308ca11c422b841f06921a1c0a980f90cfa1a84056834304fa09ac10e85650d2103ee07d825b0d2103ee0b082550035030e50180308027099c00985d6817729c41a8801a800b22340028886812f058404b401784b2005a050c21104060282013c653004e082c332408188f20e7a013c62d0556009c0ab866d0b7a0204334821509f2027e04f8a650186))) (q (q (ReplayFast.packedGroup 6 0x75c000800f85ae003a012c00504be1dd42d340058046097c12d824d00ce009400280338eea199a002c00500571dd401c4025804a02ac0168005807e05a40024025871e062c16b8029059205a4002805d007e00dc18580ff004a02c2014c0a900ca09dc1008656804b016c0bc82e505c20b8c0e0402384be150403f811b04b6180c2dc803f0b42184400285b9000605740f085da80430024001807d137e07e200bc0cb111100263ba800b002e003c0048024801f000c37581368013080c03d800e80070164001800b00a1000e0f6800b00621e2c0e481eb003a006c001804702ea0024131802500c20082004c009047a0c9c3e1806a803b258c00d400980120084040400f8b6a00b4325865506460342006c5d90c260b7405c4001808a00340118115022e046400c8065015e09f407680d30002047c03a8a6b048a00740394001823207cc00c806501da034c13e80af01d2041406f807900e60a5c00e8347009209141ec89fb02420f8403780710002104c1a1833d0166115c1b2805504d610fc04a800e8047006c1458019001a0464022811700f2025c039400d8416003200ec17f0aae048200cc01d0032036407380a5003a013c011808507de03d200cc04f003200ac04280b50469008e00c802b010a09f413f80a501ce036200ec0f5010a00640158101003a0294026839d04fa070c060846508ce036422b83e3052e0d1c075826d0832076c03187a0803b039c06c804102020e44042818b003200ac13f8a630962121c15480a1021e029a00cc0190416031a00cc0a501ea021408080190182036200cc28d00050056449846707c603a42a6401384aa05842284011801600c2002c005003d002e501800583ae001400d8963001602ec3ba808f0f32032409483550d5218bc2b6805701f100160eb8339002a006c0058963005200cc0958a93011e004400982010eea00141aa86af0e42024430c8733003a03c406681db0b99004e01982010eea004c1a98019008a0274032806c80330b5c36b80f280230ce401380a30206008c00880190fee1aea011c15d018604344e989cb00460f140db40c3919a1dcc45640a390fe227408688608127151c16b81168083036416b8100802f005c16b800c802f165c0208655018605a438b801704c21c42020c0931406007a00bc1110b2e003406b80e9002e0dac0898469018a0f7405140178b2e010400b80fb0969010602086e90b2e1f8c32a401781ae1c5c32a80570b2d00360068016805b0034016400b801a002a022c00d0089033e00680ce823b003408e4101801a0402077c00d01dd04860068580823f00342cc411b801a183a08cc00d0b4502ae00680aa811700340454117801a150a036c00d00d9014e0068052822b00342cf4105801a12ea06fc00d09790356006872e81a700342c440bf801a181205cc00d0c2d0276006861480e700342d5405f801a1c9a01ac00d0e3d00be00686dc803b003439a401b801a00d200ac00d0171004e35782cd01210036106800d017e004a006ca03003a0054006813b02090036018824d002a00744fe800d0422034c09a809c8027005400e8105027604c400680d300250036006813b14060eac02f801c801b1dd400d813114060ce4126800d0422034c04e802f0041006e501801c801b0844006877500e5004e22181c88023016400f80d50022280c100820b03ae006c4b3806912d60c9434e801304ce03cc353869706f60e0c1e78075096605dc1e540d590f2280c1068969008a04a44a9401f905e20e441d805910160354094801e81ab0164405801901aa20d40d88427112a0eec15e823881ab01640f5883105a2202c0db883b084e225406a801e816b062405a40db81be036c07b403b80761d8a089c5ef077103260e880c90f59009601286548223165c049c655007e035a033c0670125033e03380ce809b019c026407b80ce01ea085c06703cd01ce03380728213019c3d4410780ce047a081c06712e1040603384d281ff019c25c40fd80ce13ba07cc0670a1103de033850281eb019c26240f380ce141a077c0670a2103ae03384c881cb019c26e40e380ce143a070c0670a450376033850081b3019c26b40d780ce1482068c06709e5031e03384cc817b019c27f40b180ce1492055c0670a5102a603384f4814f019c26140a580ce1342050c06709a9027e03384fa8123019c298408b80ce13a2043c06709bd021603384c08107019c275407f80ce139a036c0670a59014e033852e809f019c265404b80ce1392021c06709c500f603384ec8073019c295402b80ce133a010c0090222007e41e801f105a01644068009108e0c9c42281b70852109c23b8895007a21043be8226803f0164406801f103e049c422401f905a04c440a86a300120b0c02c880d0032287c1938846802b08440108015003e0224347875502a619ea00fc01500ce0d5c126802b0bea138403683930f4a007a015c01500ce00ac28d809b02a61432015c015004a01e42c882a507a2054c09d84110d9e28f4359402580ce13cc2da864f00f2188a00ac02b00ce009432a807b0c4616d40a980150c7d0096033802b004a133429d85610b2e01940a9857f002b000c0bf801503de0882012c153005605a401286d50db61b4a012c02b02d2009434a86db0d250096033802b02d20ec400a84b70e2d00561d8828f0276) (ReplayFast.packedGroup 4 0x1dd42df40038eea000c006862e8007005400b80150012006c3ba800f005a003431482df0006187c0098069004d004e00981530c39005e01680a9018203f200ac20b00130024311400f8a920036004800b000200c2003c0450ace15ac1758562800b00fc5098a4c80070a0400a40018036001c0018263000a01642ab822f045602dc000800d02a6057a006c18b050201dc00b40018556003400c80010a2a1514299809303b100360a9816502d2162a003c00500b208bc11580b700ee0722002c7750006096c1318007000a00040068079013603ba006c09d011602fc04c81970059001600380030216098c155825b049a0b5c3ac80050532080429e85fd0bfe168406740058006042c126800705ae1d64131811d04b6003401080c1010e020c02580e506820012006c0e306be010a003c00304c60474085825b049a0034003809104020384175809e800f000c131824d04b60474006800700ca00ec03a82010e42166c02b865a801b02e4029805f000200bc0c780ad04020a9c01a40078556093401e8619000e03a401085bf05d61802003c00d0079001618c82e70326001a001c25f000a000c13180d48007075c012800f0046097c00181d70056019402c8302804b008c12f8109005200ca002c02304be0094002802d021200a2002c025000a)) (q (ReplayFast.packedGroup 2 0x3a4000800f000a0804003400581d201141268004801f000408386930ac205a400f4009801201a405e40098006093404480db001201a42b04009808a00161dc846b07ae11a41ee80050001000e2b3801b001603dc314803f003e05740b4867303221a9a000c00f00060024044802d00020b5c046400f8006) (ReplayFast.packedGroup 1 0x1d001a0044001824d0012000407e80bd008a03cc08582eb04020372000c00b049a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14668 : (runProg 6 (evenMask 217) (s14668,get4 s14668 0) p14668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h74 h82 h84 h86 h88 h90 h102 h104 h106 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u90 (R u74 Z495 74) 90) 106)
  have u76 := (R u106 (R u90 (R u74 Z501 74) 90) 106)
  have u78 := (R u106 (R u90 (R u74 Z504 74) 90) 106)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u90 (R u82 (R u74 Z1322 74) 82) 90)
  have u92 := (R u90 (R u82 (R u74 Z1328 74) 82) 90)
  have u94 := (R u90 (R u82 (R u74 Z1331 74) 82) 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u114 := (R (R (R u82 (R (R Z913 u66 66) u81 81) 82) u84 84) u86 86)
  have u98 := (R u114 (R u106 (R u102 Z1755 102) 106) 114)
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u114 (R u113 (R u82 Z2571 82) 113) 114)
  have u118 := (R u114 (R u113 (R u82 Z2574 82) 113) 114)
  have good : Claims4 f s14668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6707 u116 116) u122 122),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u104 (R u102 Z2057 102) 104),Z3542,(R Z5171 u78 78)⟩,⟨⟨Z354,(R (R Z6981 u92 92) u122 122),Z354,Z354⟩,Z2364,Z3810,(R Z5362 u86 86)⟩,⟨⟨Z941,(R Z7444 u98 98),Z941,Z941⟩,(R u104 (R u88 Z2895 88) 104),(R Z4791 u86 86),(R Z5777 u36 36)⟩,⟨⟨Z1509,(R (R Z7683 u92 92) u118 118),Z1509,Z1509⟩,(R u127 Z3252 127),(R Z4999 u76 76),(R Z6348 u122 122)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6788,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z2107 u42 42),Z3620,(R (R Z5197 u84 84) u86 86)⟩,⟨⟨Z585,(R (R Z7036 u118 118) u122 122),Z585,Z585⟩,(R u63 (R u15 Z2421 15) 63),Z3860,(R Z5409 u86 86)⟩,⟨⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z7567 u89 89) u92 92) u94 94),(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,(R u127 Z3063 127),(R Z4867 u36 36),Z5837⟩,⟨⟨(R Z1630 u24 24),(R (R Z7709 u94 94) u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u63 Z3274 63),(R Z5050 u76 76),(R (R Z6532 u94 94) u122 122)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6835 u94 94),(R Z164 u36 36),(R Z164 u36 36)⟩,Z2235,Z3680,(R Z5256 u84 84)⟩,⟨⟨(R u15 Z728 15),(R Z7348 u94 94),(R u15 Z728 15),(R u15 Z728 15)⟩,(R u49 Z2597 49),(R (R Z4733 u76 76) u78 78),(R Z5614 u36 36)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z7596 u89 89) u98 98) u122 122),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u63 Z3128 63),(R (R Z4917 u76 76) u78 78),(R Z6027 u122 122)⟩,⟨⟨(R Z1788 u36 36),(R (R Z7761 u98 98) u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z3326,(R (R Z5073 u78 78) u86 86),Z6571⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6930 u118 118),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u106 Z2280 106),Z3746,(R Z5305 u84 84)⟩,⟨⟨(R u15 Z763 15),(R Z7417 u89 89),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u63 Z2808 63),(R (R Z4758 u36 36) u78 78),(R Z5709 u36 36)⟩,⟨⟨Z1404,(R (R Z7643 u92 92) u98 98),Z1404,Z1404⟩,(R (R Z3224 u118 118) u122 122),(R (R (R Z4942 u36 36) u76 76) u86 86),(R Z6100 u122 122)⟩,⟨⟨(R Z1894 u38 38),(R (R Z7848 u118 118) u122 122),(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3451,(R Z5136 u78 78),Z6659⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z6715,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u104 Z2063 104),Z3575,(R Z5183 u78 78)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z6988 u94 94),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z2377,Z3826,(R Z5371 u86 86)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u115 115),(R (R Z7450 u98 98) u116 116),(R (R (R Z967 u81 81) u84 84) u115 115),(R (R (R Z967 u81 81) u84 84) u115 115)⟩,(R u49 Z2932 49),(R Z4798 u86 86),(R Z5781 u36 36)⟩,⟨⟨Z1516,(R (R (R Z7687 u92 92) u118 118) u122 122),Z1516,Z1516⟩,(R u127 Z3258 127),(R Z5009 u76 76),(R (R Z6455 u92 92) u98 98)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6815 u89 89) u116 116),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u106 Z2163 106),Z3637,(R (R Z5204 u84 84) u86 86)⟩,⟨⟨(R Z591 u10 10),(R Z7304 u116 116),(R Z591 u10 10),(R Z591 u10 10)⟩,(R u127 (R u79 Z2447 79) 127),Z3868,(R Z5414 u86 86)⟩,⟨⟨Z1096,(R (R (R Z7576 u89 89) u92 92) u118 118),Z1096,Z1096⟩,Z3087,Z4898,Z5864⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7724 u94 94) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3294 127),(R Z5054 u76 76),(R Z6540 u98 98)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z6875 u116 116),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z2240,Z3697,(R Z5266 u84 84)⟩,⟨⟨(R u79 Z742 79),(R (R Z7352 u94 94) u122 122),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2665,(R Z4739 u76 76),Z5652⟩,⟨⟨Z1341,(R (R Z7627 u89 89) u116 116),Z1341,Z1341⟩,(R u127 Z3166 127),(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z6063 u98 98)⟩,⟨⟨Z1800,(R (R Z7765 u98 98) u122 122),Z1800,Z1800⟩,Z3357,(R (R Z5080 u78 78) u86 86),(R Z6591 u116 116)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z6941,(R Z270 u38 38),(R Z270 u38 38)⟩,Z2300,Z3760,(R Z5310 u84 84)⟩,⟨⟨(R u15 Z767 15),(R Z7426 u92 92),(R u15 Z767 15),(R u15 Z767 15)⟩,(R u63 Z2826 63),(R Z4765 u78 78),(R Z5716 u36 36)⟩,⟨⟨Z1414,(R (R (R Z7650 u92 92) u98 98) u118 118),Z1414,Z1414⟩,(R (R (R Z3228 u94 94) u118 118) u122 122),(R (R Z4949 u76 76) u86 86),Z6264⟩,⟨(R (R Z1923 u97 97) u117 117),Z3458,(R Z5144 u78 78),(R Z6668 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6728 u116 116),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u104 (R u102 Z2070 102) 104),Z3589,(R Z5188 u78 78)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z6998 u98 98) u116 116),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,(R u106 (R u102 Z2385 102) 106),Z3831,(R (R Z5379 u36 36) u86 86)⟩,⟨⟨Z990,(R Z7478 u122 122),Z990,Z990⟩,(R (R (R Z2989 u26 26) u42 42) u50 50),Z4846,(R Z5785 u36 36)⟩,⟨⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7692 u94 94) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3266 63),(R (R Z5017 u36 36) u76 76),(R Z6479 u92 92)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6821 u92 92),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u106 (R Z2183 u98 98) 106) u122 122),Z3645,(R (R Z5212 u36 36) u84 84)⟩,⟨⟨(R u15 Z630 15),(R (R Z7332 u92 92) u94 94),(R u15 Z630 15),(R u15 Z630 15)⟩,Z2477,Z3877,(R Z5465 u36 36)⟩,⟨⟨(R u88 Z1156 88),(R (R Z7582 u89 89) u94 94),(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z3096,Z4903,Z5870⟩,⟨⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z7728 u94 94) u118 118),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R u127 Z3299 127),(R (R Z5060 u78 78) u84 84),(R Z6555 u98 98)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z6881 u116 116) u118 118),(R u1 Z201 1),(R u1 Z201 1)⟩,Z2249,Z3716,(R (R Z5274 u36 36) u84 84)⟩,⟨⟨(R u79 Z750 79),(R Z7390 u118 118),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u49 Z2706 49),(R Z4747 u76 76),(R Z5669 u36 36)⟩,⟨⟨(R (R Z1389 u89 89) u92 92),(R (R (R Z7632 u89 89) u118 118) u122 122),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z3191,(R (R Z4929 u76 76) u84 84),Z6079⟩,⟨⟨(R (R Z1817 u97 97) u115 115),(R Z7790 u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,Z3392,(R (R Z5085 u78 78) u86 86),Z6607⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z6960 u89 89) u94 94),(R u15 Z305 15),(R u15 Z305 15)⟩,Z2342,Z3764,(R Z5341 u86 86)⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z7432 u92 92) u118 118),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,Z2860,(R Z4771 u84 84),Z5751⟩,⟨⟨Z1471,(R Z7662 u92 92),Z1471,Z1471⟩,(R u63 Z3237 63),(R Z4980 u76 76),(R Z6290 u122 122)⟩,⟨(R (R u102 (R Z1975 u98 98) 102) u118 118),Z3498,(R (R Z5149 u36 36) u78 78),(R Z6683 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6777 u118 118),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u104 Z2074 104),Z3615,(R Z5192 u78 78)⟩,⟨⟨(R u15 Z519 15),(R Z7029 u118 118),(R u15 Z519 15),(R u15 Z519 15)⟩,Z2401,Z3848,(R Z5404 u86 86)⟩,⟨⟨Z1048,(R Z7485 u122 122),Z1048,Z1048⟩,(R u63 Z3024 63),(R Z4863 u36 36),Z5824⟩,⟨⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7696 u94 94) u98 98) u122 122),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u63 Z3270 63),(R Z5033 u76 76),(R (R Z6496 u94 94) u98 98)⟩⟩,⟨⟨⟨Z152,(R (R Z6827 u92 92) u118 118),Z152,Z152⟩,Z2204,Z3665,(R Z5244 u84 84)⟩,⟨⟨Z691,(R (R Z7342 u92 92) u122 122),Z691,Z691⟩,Z2503,Z4033,Z5486⟩,⟨⟨(R u88 Z1216 88),(R (R (R Z7587 u89 89) u94 94) u122 122),(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R Z4910 u76 76) u78 78),Z5955⟩,⟨⟨Z1765,(R (R (R Z7732 u94 94) u118 118) u122 122),Z1765,Z1765⟩,Z3320,(R (R Z5069 u78 78) u84 84),(R (R Z6563 u98 98) u118 118)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z6921 u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u106 Z2269 106),Z3735,(R Z5290 u84 84)⟩,⟨⟨(R u15 Z759 15),(R (R Z7396 u116 116) u122 122),(R u15 Z759 15),(R u15 Z759 15)⟩,(R (R Z2774 u38 38) u50 50),(R (R Z4751 u78 78) u84 84),Z5703⟩,⟨⟨Z1400,(R (R Z7639 u92 92) u94 94),Z1400,Z1400⟩,Z3197,(R (R Z4935 u76 76) u84 84),Z6088⟩,⟨⟨(R (R Z1868 u98 98) u116 116),(R (R Z7816 u116 116) u122 122),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,Z3397,(R Z5101 u78 78),Z6615⟩⟩,⟨⟨⟨(R u79 Z340 79),(R (R Z6972 u92 92) u98 98),(R u79 Z340 79),(R u79 Z340 79)⟩,Z2348,Z3773,(R Z5351 u86 86)⟩,⟨⟨Z917,(R Z7439 u94 94),Z917,Z917⟩,(R (R Z2882 u24 24) u40 40),(R Z4782 u84 84),(R Z5766 u36 36)⟩,⟨⟨(R Z1497 u94 94),(R (R Z7679 u92 92) u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u127 Z3248 127),(R Z4988 u76 76),(R Z6312 u98 98)⟩,⟨(R Z2001 u40 40),Z3517,(R (R Z5155 u36 36) u78 78),(R Z6696 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6708 u116 116) u122 122),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u104 (R u102 Z2058 102) 104),Z3543,(R Z5179 u78 78)⟩,⟨⟨Z364,(R (R Z6982 u94 94) u98 98),Z364,Z364⟩,(R (R Z2369 u38 38) u42 42),Z3813,(R (R Z5363 u36 36) u86 86)⟩,⟨⟨Z943,(R Z7445 u98 98),Z943,Z943⟩,(R u104 (R u88 Z2905 88) 104),(R Z4795 u86 86),(R Z5778 u36 36)⟩,⟨⟨Z1510,(R (R Z7684 u92 92) u122 122),Z1510,Z1510⟩,(R u127 Z3253 127),(R Z5000 u76 76),(R Z6436 u89 89)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6790 u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z2108 u42 42),Z3632,(R (R (R Z5198 u36 36) u84 84) u86 86)⟩,⟨⟨(R Z587 u10 10),(R Z7295 u92 92),(R Z587 u10 10),(R Z587 u10 10)⟩,(R u127 (R u79 Z2437 79) 127),Z3861,(R Z5411 u86 86)⟩,⟨⟨Z1084,(R (R (R Z7568 u89 89) u92 92) u98 98),Z1084,Z1084⟩,Z3071,Z4882,Z5853⟩,⟨⟨(R Z1631 u24 24),(R (R Z7711 u94 94) u122 122),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z3291 127),(R Z5051 u76 76),(R Z6535 u98 98)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z6836 u94 94) u116 116),(R Z165 u36 36),(R Z165 u36 36)⟩,Z2236,Z3682,(R Z5257 u84 84)⟩,⟨⟨(R u15 Z732 15),(R Z7349 u94 94),(R u15 Z732 15),(R u15 Z732 15)⟩,(R u49 Z2598 49),(R (R Z4734 u76 76) u84 84),(R Z5615 u36 36)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z7606 u89 89),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R u63 Z3140 63),(R (R Z4918 u76 76) u78 78),Z6040⟩,⟨⟨(R Z1789 u36 36),(R (R Z7762 u98 98) u122 122),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3327,(R (R Z5075 u78 78) u86 86),Z6572⟩⟩,⟨⟨⟨Z247,(R Z6931 u122 122),Z247,Z247⟩,(R u106 Z2282 106),Z3756,(R Z5307 u84 84)⟩,⟨⟨(R u15 Z764 15),(R (R Z7422 u89 89) u122 122),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u63 Z2811 63),(R Z4760 u78 78),(R Z5713 u36 36)⟩,⟨⟨Z1411,(R (R Z7644 u92 92) u98 98),Z1411,Z1411⟩,(R (R (R Z3225 u94 94) u118 118) u122 122),(R (R Z4944 u76 76) u86 86),(R Z6246 u92 92)⟩,⟨⟨(R Z1896 u38 38),(R (R Z7849 u116 116) u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,Z3452,(R Z5137 u78 78),Z6660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6719 u92 92),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u104 (R u102 Z2067 102) 104),Z3581,(R Z5185 u78 78)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z6989 u94 94) u116 116),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R u106 (R u102 Z2379 102) 106),Z3828,(R Z5372 u86 86)⟩,⟨⟨Z978,(R (R Z7451 u98 98) u118 118),Z978,Z978⟩,Z2966,Z4807,(R Z5782 u36 36)⟩,⟨⟨Z1520,(R (R Z7688 u94 94) u98 98),Z1520,Z1520⟩,(R u127 Z3259 127),(R Z5010 u76 76),(R (R Z6456 u92 92) u98 98)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z6817 u89 89) u122 122),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u106 (R u74 Z2166 74) 106),Z3639,(R (R Z5205 u84 84) u86 86)⟩,⟨⟨Z618,(R Z7306 u122 122),Z618,Z618⟩,Z2454,Z3874,(R Z5415 u86 86)⟩,⟨⟨Z1129,(R (R (R Z7577 u89 89) u92 92) u122 122),Z1129,Z1129⟩,Z3091,Z4900,Z5865⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7725 u94 94) u118 118),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3295 127),(R Z5055 u76 76),(R Z6547 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R Z6876 u118 118),(R (R (R Z193 u66 66) u76 76) u84 84),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,Z2241,Z3701,(R (R Z5269 u36 36) u84 84)⟩,⟨⟨(R u79 Z743 79),(R (R Z7359 u98 98) u116 116),(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R Z2668 u36 36) u50 50),(R Z4740 u76 76),(R Z5653 u36 36)⟩,⟨⟨Z1343,(R (R Z7629 u89 89) u122 122),Z1343,Z1343⟩,Z3177,(R (R Z4924 u76 76) u84 84),Z6068⟩,⟨⟨(R Z1813 u97 97),(R (R (R Z7766 u98 98) u116 116) u118 118),(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z3359,(R (R Z5082 u78 78) u86 86),(R Z6595 u118 118)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z6943 u116 116),(R Z272 u38 38),(R Z272 u38 38)⟩,Z2318,Z3761,(R Z5311 u84 84)⟩,⟨⟨(R u15 Z768 15),(R Z7429 u92 92),(R u15 Z768 15),(R u15 Z768 15)⟩,(R u127 Z2840 127),(R Z4766 u78 78),Z5746⟩,⟨⟨(R Z1418 u26 26),(R (R (R Z7651 u92 92) u98 98) u122 122),(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R (R (R Z3229 u94 94) u118 118) u122 122),(R (R Z4950 u76 76) u86 86),Z6279⟩,⟨(R u104 (R u102 Z1952 102) 104),Z3460,(R Z5145 u78 78),Z6675⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z6764,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,(R u104 (R u102 Z2071 102) 104),Z3595,(R Z5189 u78 78)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z6999 u98 98) u118 118),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,(R u106 Z2386 106),Z3832,(R (R Z5380 u36 36) u86 86)⟩,⟨⟨Z1023,Z7479,Z1023,Z1023⟩,(R (R (R Z2990 u26 26) u42 42) u50 50),(R Z4849 u36 36),(R Z5786 u36 36)⟩,⟨⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7693 u94 94) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z3267 63),(R (R Z5018 u36 36) u76 76),(R Z6480 u92 92)⟩⟩,⟨⟨⟨Z141,(R Z6824 u92 92),Z141,Z141⟩,Z2189,Z3649,(R Z5221 u84 84)⟩,⟨⟨(R u15 Z634 15),(R (R Z7333 u92 92) u98 98),(R u15 Z634 15),(R u15 Z634 15)⟩,(R Z2478 u40 40),Z3880,(R Z5469 u36 36)⟩,⟨⟨(R u88 Z1161 88),(R (R Z7584 u89 89) u94 94),(R u88 Z1161 88),(R u88 Z1161 88)⟩,(R (R Z3118 u116 116) u122 122),(R (R (R Z4904 u76 76) u78 78) u84 84),Z5871⟩,⟨⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R Z7729 u94 94) u122 122),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,(R u127 Z3300 127),(R (R Z5061 u78 78) u84 84),(R Z6556 u98 98)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z6882 u116 116) u122 122),(R u1 Z211 1),(R u1 Z211 1)⟩,Z2252,Z3719,(R (R Z5275 u36 36) u84 84)⟩,⟨⟨(R u79 Z753 79),(R Z7391 u122 122),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u49 Z2707 49),(R Z4748 u76 76),(R Z5670 u36 36)⟩,⟨⟨(R (R Z1390 u89 89) u92 92),(R (R (R Z7633 u92 92) u94 94) u98 98),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z3194,(R (R Z4931 u76 76) u84 84),Z6080⟩,⟨⟨(R u104 Z1849 104),(R (R Z7794 u116 116) u118 118),(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z3393,(R (R Z5086 u78 78) u86 86),Z6608⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z6961 u89 89) u98 98),(R u15 Z308 15),(R u15 Z308 15)⟩,Z2343,Z3765,(R Z5348 u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z7433 u92 92) u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2870,(R (R Z4774 u36 36) u84 84),(R Z5763 u36 36)⟩,⟨⟨(R (R Z1494 u89 89) u94 94),(R (R Z7666 u92 92) u122 122),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,(R u63 Z3238 63),(R (R Z4981 u36 36) u76 76),(R Z6292 u122 122)⟩,⟨Z1977,Z3500,(R (R Z5152 u36 36) u78 78),(R Z6688 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z6778 u122 122),Z88,Z88⟩,(R u104 Z2081 104),Z3617,(R (R Z5193 u84 84) u86 86)⟩,⟨⟨(R u79 Z556 79),(R Z7030 u122 122),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u63 (R u15 Z2411 15) 63),Z3849,(R Z5405 u86 86)⟩,⟨⟨Z1049,(R (R Z7486 u116 116) u118 118),Z1049,Z1049⟩,(R u63 Z3025 63),(R Z4864 u36 36),Z5827⟩,⟨⟨(R u127 (R u79 Z1599 79) 127),(R Z7697 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u63 Z3271 63),(R Z5035 u76 76),(R Z6512 u94 94)⟩⟩,⟨⟨⟨Z153,(R (R Z6828 u92 92) u122 122),Z153,Z153⟩,Z2212,Z3666,(R Z5245 u84 84)⟩,⟨⟨(R Z693 u10 10),(R (R Z7343 u94 94) u98 98),(R Z693 u10 10),(R Z693 u10 10)⟩,(R u49 Z2514 49),(R Z4109 u76 76),(R Z5598 u36 36)⟩,⟨⟨(R u88 Z1217 88),(R (R Z7593 u89 89) u98 98),(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R (R Z3122 u92 92) u116 116),(R (R (R Z4911 u36 36) u76 76) u78 78),(R Z5991 u98 98)⟩,⟨⟨Z1783,(R (R Z7745 u98 98) u116 116),Z1783,Z1783⟩,Z3322,(R (R Z5070 u78 78) u84 84),(R (R Z6564 u98 98) u118 118)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6922 u98 98),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u106 Z2270 106),Z3739,(R Z5291 u84 84)⟩,⟨⟨(R u15 Z760 15),(R (R Z7397 u118 118) u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,(R (R Z2776 u38 38) u50 50),(R (R Z4752 u78 78) u86 86),Z5704⟩,⟨⟨Z1401,(R (R (R Z7640 u92 92) u94 94) u116 116),Z1401,Z1401⟩,Z3199,(R (R Z4936 u76 76) u84 84),(R Z6095 u118 118)⟩,⟨⟨Z1871,(R (R Z7817 u118 118) u122 122),Z1871,Z1871⟩,Z3399,(R Z5123 u78 78),(R Z6619 u116 116)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z6977 u92 92),(R u79 Z343 79),(R u79 Z343 79)⟩,Z2351,Z3793,(R (R Z5353 u36 36) u86 86)⟩,⟨⟨Z922,(R Z7440 u94 94),Z922,Z922⟩,(R (R Z2883 u24 24) u40 40),(R Z4783 u84 84),(R Z5767 u36 36)⟩,⟨⟨Z1502,(R (R Z7680 u92 92) u118 118),Z1502,Z1502⟩,(R u127 Z3249 127),(R Z4989 u76 76),Z6328⟩,⟨(R Z2002 u40 40),Z3521,(R (R Z5156 u36 36) u78 78),(R Z6700 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6711 u118 118) u122 122),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u104 (R u102 Z2059 102) 104),Z3553,(R Z5180 u78 78)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z6983 u94 94),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R (R Z2373 u38 38) u42 42),Z3814,(R Z5369 u86 86)⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R Z7447 u98 98),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,(R u49 Z2920 49),(R Z4796 u86 86),(R Z5779 u36 36)⟩,⟨⟨Z1514,(R (R (R Z7685 u92 92) u116 116) u118 118),Z1514,Z1514⟩,(R u127 Z3255 127),(R (R Z5002 u36 36) u76 76),(R (R Z6440 u89 89) u116 116)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6792 u122 122),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u106 Z2110 106),Z3633,(R (R Z5200 u84 84) u86 86)⟩,⟨⟨(R Z588 u10 10),(R Z7296 u94 94),(R Z588 u10 10),(R Z588 u10 10)⟩,(R u127 (R u79 Z2443 79) 127),Z3863,(R Z5412 u86 86)⟩,⟨⟨Z1085,(R (R Z7573 u89 89) u92 92),Z1085,Z1085⟩,Z3085,Z4890,Z5858⟩,⟨⟨(R (R Z1655 u92 92) u94 94),(R (R Z7720 u94 94) u116 116),(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,(R u127 Z3292 127),(R Z5052 u76 76),(R Z6536 u98 98)⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R (R Z6837 u94 94) u118 118),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,Z2237,Z3686,(R (R Z5258 u36 36) u84 84)⟩,⟨⟨(R u15 Z735 15),(R (R Z7350 u94 94) u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,(R u49 Z2610 49),(R (R Z4735 u76 76) u86 86),Z5648⟩,⟨⟨(R Z1259 u26 26),(R (R Z7620 u89 89) u116 116),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u127 Z3153 127),(R (R Z4919 u76 76) u78 78),Z6044⟩,⟨⟨Z1791,(R (R Z7763 u98 98) u116 116),Z1791,Z1791⟩,Z3328,(R (R Z5077 u78 78) u86 86),Z6587⟩⟩,⟨⟨⟨Z261,(R Z6934 u92 92),Z261,Z261⟩,(R Z2293 u76 76),Z3758,(R Z5308 u84 84)⟩,⟨⟨(R u15 Z765 15),(R (R Z7423 u92 92) u94 94),(R u15 Z765 15),(R u15 Z765 15)⟩,(R u63 Z2814 63),(R Z4762 u78 78),(R Z5714 u36 36)⟩,⟨⟨Z1412,(R (R Z7647 u92 92) u98 98),Z1412,Z1412⟩,(R (R Z3226 u94 94) u122 122),(R (R Z4946 u76 76) u86 86),(R Z6250 u94 94)⟩,⟨⟨(R u102 Z1899 102),(R (R Z7850 u116 116) u122 122),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3455,(R (R Z5138 u36 36) u78 78),(R Z6664 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z6720 u94 94),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u104 (R u102 Z2068 102) 104),Z3586,(R Z5186 u78 78)⟩,⟨⟨(R u88 Z391 88),(R (R Z6991 u94 94) u122 122),(R u88 Z391 88),(R u88 Z391 88)⟩,(R u106 Z2380 106),Z3829,(R (R Z5374 u36 36) u86 86)⟩,⟨⟨Z979,(R (R Z7452 u98 98) u122 122),Z979,Z979⟩,(R (R Z2986 u42 42) u50 50),(R Z4839 u36 36),(R Z5783 u36 36)⟩,⟨⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7689 u94 94) u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z3263 127),(R (R Z5013 u36 36) u76 76),(R Z6464 u92 92)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6818 u92 92) u94 94),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u106 (R u74 Z2169 74) 106),Z3641,(R (R Z5206 u84 84) u86 86)⟩,⟨⟨(R u15 Z621 15),(R (R Z7330 u89 89) u118 118),(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z2475 u40 40),Z3875,(R Z5416 u86 86)⟩,⟨⟨(R Z1153 u24 24),(R (R (R Z7578 u89 89) u94 94) u98 98),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z3093,Z4901,Z5868⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7726 u94 94) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3296 127),(R Z5056 u76 76),(R Z6548 u98 98)⟩⟩,⟨⟨⟨Z194,(R Z6879 u118 118),Z194,Z194⟩,Z2242,Z3703,(R (R Z5271 u36 36) u84 84)⟩,⟨⟨(R u79 Z746 79),(R (R Z7360 u98 98) u118 118),(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R Z2670 u36 36) u50 50),(R (R Z4741 u36 36) u76 76),Z5661⟩,⟨⟨Z1366,(R (R (R Z7630 u89 89) u116 116) u118 118),Z1366,Z1366⟩,Z3185,(R (R Z4926 u76 76) u84 84),Z6071⟩,⟨⟨(R (R Z1814 u97 97) u115 115),(R (R (R Z7767 u98 98) u116 116) u122 122),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z3375,(R (R Z5083 u78 78) u86 86),(R Z6599 u122 122)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u78 78) u86 86),(R Z6945 u122 122),(R (R (R Z294 u66 66) u78 78) u86 86),(R (R (R Z294 u66 66) u78 78) u86 86)⟩,Z2319,Z3762,(R Z5312 u84 84)⟩,⟨⟨(R u79 Z792 79),(R Z7430 u92 92),(R u79 Z792 79),(R u79 Z792 79)⟩,(R u127 Z2852 127),(R Z4767 u78 78),Z5748⟩,⟨⟨Z1452,(R Z7655 u92 92),Z1452,Z1452⟩,(R u63 Z3232 63),(R (R Z4951 u76 76) u86 86),Z6280⟩,⟨(R u104 (R u102 Z1954 102) 104),Z3464,(R Z5146 u78 78),Z6676⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6768 u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u104 (R u102 Z2072 102) 104),Z3596,(R Z5190 u78 78)⟩,⟨⟨(R u1 Z426 1),(R (R Z7000 u98 98) u122 122),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u102 Z2388 102),Z3842,(R (R Z5381 u36 36) u86 86)⟩,⟨⟨Z1025,(R Z7480 u116 116),Z1025,Z1025⟩,(R (R (R Z2991 u26 26) u42 42) u50 50),Z4853,(R Z5787 u36 36)⟩,⟨⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z3268 63),(R (R Z5019 u36 36) u76 76),(R (R Z6484 u92 92) u116 116)⟩⟩,⟨⟨⟨Z147,(R Z6825 u92 92),Z147,Z147⟩,Z2191,Z3661,(R Z5236 u84 84)⟩,⟨⟨(R u79 Z659 79),(R Z7338 u92 92),(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z2479 u40 40),Z3881,(R Z5470 u36 36)⟩,⟨⟨(R u88 Z1162 88),(R (R (R Z7585 u89 89) u94 94) u116 116),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z4905 u76 76) u78 78) u86 86),Z5872⟩,⟨⟨(R (R (R Z1736 u36 36) u42 42) u50 50),(R (R (R Z7730 u94 94) u116 116) u118 118),(R (R (R Z1736 u36 36) u42 42) u50 50),(R (R (R Z1736 u36 36) u42 42) u50 50)⟩,Z3317,(R (R (R Z5063 u36 36) u78 78) u84 84),(R (R Z6559 u98 98) u116 116)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z6883 u118 118) u122 122),(R u1 Z213 1),(R u1 Z213 1)⟩,Z2261,Z3729,(R (R Z5276 u36 36) u84 84)⟩,⟨⟨(R u79 Z757 79),(R Z7394 u122 122),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u49 Z2719 49),(R Z4749 u76 76),(R Z5671 u36 36)⟩,⟨⟨(R Z1392 u92 92),(R (R Z7637 u92 92) u94 94),(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z3195,(R (R Z4933 u76 76) u84 84),Z6084⟩,⟨⟨(R u104 Z1851 104),(R (R Z7795 u116 116) u122 122),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3394,(R (R Z5087 u78 78) u86 86),Z6611⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R Z6970 u89 89) u122 122),(R u15 Z309 15),(R u15 Z309 15)⟩,Z2344,Z3769,(R Z5349 u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z7434 u94 94) u98 98),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2880 u40 40),(R Z4780 u84 84),(R Z5764 u36 36)⟩,⟨⟨(R (R Z1495 u89 89) u94 94),(R (R Z7677 u92 92) u122 122),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R u63 Z3241 63),(R Z4983 u76 76),(R Z6304 u92 92)⟩,⟨Z1989,Z3505,(R (R Z5153 u36 36) u78 78),(R Z6691 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6781 u92 92),(R u1 Z91 1),(R u1 Z91 1)⟩,Z2083,Z3618,(R (R Z5195 u84 84) u86 86)⟩,⟨⟨(R u79 Z557 79),(R (R Z7034 u116 116) u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,(R u63 (R u15 Z2417 15) 63),Z3854,(R Z5406 u86 86)⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z7487 u116 116) u122 122),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,(R u127 Z3050 127),(R Z4865 u36 36),Z5828⟩,⟨⟨Z1606,(R Z7699 u94 94),Z1606,Z1606⟩,(R u63 Z3272 63),(R Z5047 u76 76),(R Z6520 u94 94)⟩⟩,⟨⟨⟨Z155,(R (R Z6829 u94 94) u98 98),Z155,Z155⟩,Z2214,Z3668,(R Z5246 u84 84)⟩,⟨⟨(R Z694 u10 10),(R Z7344 u94 94),(R Z694 u10 10),(R Z694 u10 10)⟩,(R u49 Z2518 49),(R Z4111 u76 76),Z5606⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z7594 u89 89) u98 98) u116 116),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122),(R (R Z4913 u76 76) u78 78),Z6015⟩,⟨⟨(R Z1786 u36 36),(R (R Z7746 u98 98) u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z3323,(R (R Z5071 u78 78) u84 84),(R (R Z6567 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z6927,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u106 Z2271 106),Z3742,(R Z5299 u84 84)⟩,⟨⟨(R u15 Z761 15),(R (R Z7411 u89 89) u92 92),(R u15 Z761 15),(R u15 Z761 15)⟩,(R (R Z2778 u38 38) u50 50),(R Z4753 u78 78),Z5706⟩,⟨⟨Z1402,(R (R (R Z7641 u92 92) u94 94) u118 118),Z1402,Z1402⟩,Z3200,(R (R Z4939 u76 76) u86 86),(R Z6096 u118 118)⟩,⟨⟨(R Z1892 u38 38),(R (R Z7841 u116 116) u122 122),(R Z1892 u38 38),(R Z1892 u38 38)⟩,Z3434,(R Z5125 u78 78),(R Z6627 u122 122)⟩⟩,⟨⟨⟨(R u79 Z346 79),(R (R Z6979 u92 92) u116 116),(R u79 Z346 79),(R u79 Z346 79)⟩,Z2352,Z3794,(R Z5360 u86 86)⟩,⟨⟨Z938,(R (R Z7441 u94 94) u116 116),Z938,Z938⟩,(R (R Z2884 u24 24) u40 40),(R Z4788 u86 86),(R Z5775 u36 36)⟩,⟨⟨Z1503,(R (R Z7681 u92 92) u122 122),Z1503,Z1503⟩,(R u127 Z3250 127),(R Z4990 u76 76),Z6332⟩,⟨(R u104 Z2004 104),Z3524,(R Z5166 u78 78),(R (R Z6703 u116 116) u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z6712 u118 118) u122 122),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u104 (R u102 Z2060 102) 104),Z3560,(R Z5182 u78 78)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z6987 u94 94),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u106 Z2375 106),Z3823,(R Z5370 u86 86)⟩,⟨⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R Z7449 u98 98),(R (R (R Z966 u81 81) u84 84) u115 115),(R (R (R Z966 u81 81) u84 84) u115 115)⟩,(R u49 Z2921 49),(R Z4797 u86 86),(R Z5780 u36 36)⟩,⟨⟨Z1515,(R (R (R Z7686 u92 92) u116 116) u122 122),Z1515,Z1515⟩,(R u127 Z3257 127),(R Z5008 u76 76),(R (R Z6452 u92 92) u94 94)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6807 u89 89) u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3635,(R (R Z5202 u84 84) u86 86)⟩,⟨⟨Z590,(R Z7297 u98 98),Z590,Z590⟩,(R u127 (R u79 Z2446 79) 127),Z3866,(R Z5413 u86 86)⟩,⟨⟨Z1086,(R (R Z7574 u89 89) u92 92),Z1086,Z1086⟩,Z3086,Z4892,Z5861⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7722 u94 94) u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3293 127),(R Z5053 u76 76),(R Z6539 u98 98)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z6838 u94 94) u122 122),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,Z2238,Z3688,(R Z5264 u84 84)⟩,⟨⟨(R u15 Z741 15),(R (R Z7351 u94 94) u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2652,(R Z4738 u76 76),Z5650⟩,⟨⟨(R Z1260 u26 26),(R (R Z7621 u89 89) u118 118),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u127 Z3154 127),(R (R Z4920 u76 76) u78 78),(R Z6056 u92 92)⟩,⟨⟨Z1796,(R (R Z7764 u98 98) u118 118),Z1796,Z1796⟩,Z3352,(R (R (R Z5078 u36 36) u78 78) u86 86),Z6588⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6936 u98 98),(R Z269 u38 38),(R Z269 u38 38)⟩,Z2295,Z3759,(R Z5309 u84 84)⟩,⟨⟨(R u15 Z766 15),(R (R Z7424 u92 92) u98 98),(R u15 Z766 15),(R u15 Z766 15)⟩,(R u63 Z2815 63),(R Z4764 u78 78),(R Z5715 u36 36)⟩,⟨⟨Z1413,(R (R (R Z7649 u92 92) u98 98) u116 116),Z1413,Z1413⟩,(R (R Z3227 u94 94) u118 118),(R (R Z4948 u76 76) u86 86),(R Z6256 u98 98)⟩,⟨⟨(R u102 Z1906 102),(R (R (R Z7852 u116 116) u118 118) u122 122),(R u102 Z1906 102),(R u102 Z1906 102)⟩,Z3456,(R Z5142 u78 78),(R Z6667 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6726,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u104 (R u102 Z2069 102) 104),Z3587,(R Z5187 u78 78)⟩,⟨⟨(R u104 Z392 104),(R Z6996 u98 98),(R u104 Z392 104),(R u104 Z392 104)⟩,(R u102 Z2382 102),Z3830,(R (R Z5378 u36 36) u86 86)⟩,⟨⟨Z980,(R Z7467 u122 122),Z980,Z980⟩,(R (R Z2987 u26 26) u50 50),Z4841,(R Z5784 u36 36)⟩,⟨⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7691 u94 94) u98 98),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3265 63),(R (R Z5015 u36 36) u76 76),(R Z6474 u92 92)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6819 u92 92) u98 98),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u106 (R u74 Z2175 74) 106),Z3642,(R (R Z5207 u84 84) u86 86)⟩,⟨⟨(R u15 Z622 15),(R (R Z7331 u89 89) u122 122),(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2476 u40 40),Z3876,(R Z5417 u86 86)⟩,⟨⟨(R Z1154 u24 24),(R (R Z7579 u89 89) u94 94),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z3094,Z4902,Z5869⟩,⟨⟨(R (R (R (R Z1733 u36 36) u38 38) u42 42) u50 50),(R (R Z7727 u94 94) u116 116),(R (R (R (R Z1733 u36 36) u38 38) u42 42) u50 50),(R (R (R (R Z1733 u36 36) u38 38) u42 42) u50 50)⟩,(R u127 Z3297 127),(R (R (R Z5057 u78 78) u84 84) u86 86),(R Z6552 u98 98)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z6880 u122 122),(R u1 Z200 1),(R u1 Z200 1)⟩,Z2248,Z3704,(R (R Z5273 u36 36) u84 84)⟩,⟨⟨(R u79 Z747 79),(R Z7389 u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z2671 u36 36) u50 50),(R Z4746 u76 76),(R Z5668 u36 36)⟩,⟨⟨(R (R Z1388 u89 89) u92 92),(R (R (R Z7631 u89 89) u116 116) u122 122),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z3188,(R (R (R Z4927 u36 36) u76 76) u84 84),Z6072⟩,⟨⟨(R (R Z1815 u97 97) u115 115),(R (R (R Z7768 u98 98) u118 118) u122 122),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,Z3380,(R (R Z5084 u78 78) u86 86),(R Z6600 u122 122)⟩⟩,⟨⟨⟨(R u15 Z302 15),(R (R Z6959 u89 89) u92 92),(R u15 Z302 15),(R u15 Z302 15)⟩,Z2339,Z3763,(R (R Z5317 u36 36) u86 86)⟩,⟨⟨(R u79 Z794 79),(R (R Z7431 u92 92) u116 116),(R u79 Z794 79),(R u79 Z794 79)⟩,Z2859,(R (R Z4768 u84 84) u86 86),Z5749⟩,⟨⟨Z1470,(R Z7656 u92 92),Z1470,Z1470⟩,(R u63 Z3234 63),(R (R Z4956 u36 36) u76 76),(R Z6282 u116 116)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z3465,(R Z5147 u78 78),(R Z6680 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6774,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u104 Z2073 104),Z3613,(R Z5191 u78 78)⟩,⟨⟨(R u15 Z518 15),(R Z7028 u116 116),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u106 (R u102 Z2391 102) 106),Z3847,(R Z5395 u86 86)⟩,⟨⟨Z1046,(R Z7481 u118 118),Z1046,Z1046⟩,(R u63 Z3019 63),Z4855,(R Z5788 u36 36)⟩,⟨⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z7695 u94 94) u98 98) u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z3269 63),(R (R Z5020 u36 36) u76 76),(R (R Z6488 u92 92) u118 118)⟩⟩,⟨⟨⟨Z149,(R (R Z6826 u92 92) u116 116),Z149,Z149⟩,Z2203,Z3663,(R (R Z5237 u36 36) u84 84)⟩,⟨⟨(R u79 Z660 79),(R (R Z7341 u92 92) u118 118),(R u79 Z660 79),(R u79 Z660 79)⟩,(R u104 Z2498 104),Z3885,(R Z5471 u36 36)⟩,⟨⟨Z1181,(R (R (R Z7586 u89 89) u94 94) u118 118),Z1181,Z1181⟩,(R (R Z3120 u92 92) u122 122),(R (R Z4908 u76 76) u78 78),(R Z5950 u122 122)⟩,⟨⟨(R (R (R Z1737 u38 38) u42 42) u50 50),(R (R (R Z7731 u94 94) u116 116) u122 122),(R (R (R Z1737 u38 38) u42 42) u50 50),(R (R (R Z1737 u38 38) u42 42) u50 50)⟩,Z3318,(R (R Z5065 u78 78) u84 84),(R (R Z6560 u98 98) u116 116)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6920 u92 92),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z2263 u36 36) u42 42),Z3733,(R Z5288 u84 84)⟩,⟨⟨Z758,(R (R Z7395 u116 116) u118 118),Z758,Z758⟩,Z2768,(R Z4750 u76 76),Z5701⟩,⟨⟨Z1399,(R (R Z7638 u92 92) u94 94),Z1399,Z1399⟩,Z3196,(R (R Z4934 u76 76) u84 84),Z6087⟩,⟨⟨(R u104 Z1862 104),(R Z7814 u122 122),(R u104 Z1862 104),(R u104 Z1862 104)⟩,Z3395,(R Z5096 u78 78),Z6612⟩⟩,⟨⟨⟨(R u15 Z320 15),(R (R Z6971 u92 92) u94 94),(R u15 Z320 15),(R u15 Z320 15)⟩,Z2345,Z3771,(R Z5350 u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7436 u94 94),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R Z2881 u24 24),(R Z4781 u84 84),(R Z5765 u36 36)⟩,⟨⟨(R (R Z1496 u89 89) u94 94),(R Z7678 u92 92),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R u63 Z3247 63),(R Z4987 u76 76),(R Z6311 u98 98)⟩,⟨Z1990,Z3506,(R (R Z5154 u36 36) u78 78),(R Z6692 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z6782 u94 94),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z2104 u42 42),Z3619,(R (R Z5196 u84 84) u86 86)⟩,⟨⟨(R (R Z562 u73 73) u76 76),(R (R Z7035 u116 116) u122 122),(R (R Z562 u73 73) u76 76),(R (R Z562 u73 73) u76 76)⟩,(R u63 (R u15 Z2420 15) 63),Z3858,(R Z5408 u86 86)⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R Z7488 u118 118) u122 122),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,(R u127 Z3051 127),(R Z4866 u36 36),Z5836⟩,⟨⟨Z1629,(R (R Z7702 u94 94) u116 116),Z1629,Z1629⟩,(R u63 Z3273 63),(R Z5048 u76 76),(R (R Z6528 u94 94) u118 118)⟩⟩,⟨⟨⟨Z158,(R Z6834 u94 94),Z158,Z158⟩,Z2217,Z3670,(R (R Z5248 u36 36) u84 84)⟩,⟨⟨Z695,(R Z7347 u94 94),Z695,Z695⟩,(R (R u49 Z2524 49) u50 50),Z4685,(R Z5613 u36 36)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z7595 u89 89) u98 98) u118 118),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R u63 Z3127 63),(R (R Z4916 u76 76) u78 78),(R Z6019 u116 116)⟩,⟨⟨(R Z1787 u36 36),(R (R Z7747 u98 98) u122 122),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z3324,(R (R Z5072 u78 78) u84 84),(R (R Z6568 u98 98) u122 122)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6929 u116 116),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u106 Z2279 106),Z3745,(R Z5301 u84 84)⟩,⟨⟨(R u15 Z762 15),(R (R Z7412 u89 89) u94 94),(R u15 Z762 15),(R u15 Z762 15)⟩,(R (R Z2779 u38 38) u50 50),(R Z4756 u78 78),Z5707⟩,⟨⟨Z1403,(R (R (R Z7642 u92 92) u94 94) u122 122),Z1403,Z1403⟩,Z3201,(R (R Z4941 u76 76) u86 86),(R Z6099 u122 122)⟩,⟨⟨(R Z1893 u38 38),(R (R Z7846 u116 116) u118 118),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3437,(R (R Z5128 u36 36) u78 78),(R Z6628 u122 122)⟩⟩,⟨⟨⟨Z353,(R (R Z6980 u92 92) u118 118),Z353,Z353⟩,Z2358,Z3797,(R Z5361 u86 86)⟩,⟨⟨Z940,(R (R Z7443 u94 94) u122 122),Z940,Z940⟩,(R (R Z2885 u24 24) u40 40),(R (R Z4789 u36 36) u86 86),(R Z5776 u36 36)⟩,⟨⟨Z1508,(R (R Z7682 u92 92) u116 116),Z1508,Z1508⟩,(R u127 Z3251 127),(R (R Z4992 u36 36) u76 76),Z6336⟩,⟨Z2029,Z3536,(R Z5170 u78 78),(R (R Z6704 u116 116) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14668 ok14668)
