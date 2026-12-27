import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s28625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878307492130979886) (lf 9002956965054864048184) (lf 57349)) (node (lf 57728185999399) (lf 105561169854504) (lf 57728185999399) (lf 57728185999399)) (node (lf 13893197967) (lf 105014367060004) (lf 13893197967) (lf 13893197967)) (node (lf 16846250171) (lf 882782497342455820) (lf 16846250171) (lf 16846250171))) (node (node (lf 79174032212100) (lf 13087211592) (lf 1098993765584699474) (lf 79174032212100)) (node (lf 133602945163411) (lf 927840484519903284) (lf 133602945163411) (lf 133602945163411)) (node (lf 827459) (lf 111057050353724) (lf 827459) (lf 827459)) (node (lf 3195157) (lf 891794094777925652) (lf 3195157) (lf 3195157))) (node (node (lf 12013723795) (lf 7084369458605781860368) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 1080977167783411784) (lf 1515577) (lf 1515577)) (node (lf 108807751488355205487820840) (lf 7305541231908302716936) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293511) (lf 7305793448880598712356) (lf 3293511) (lf 3293511))) (node (node (lf 85837127663781805736280076) (lf 837755297430192156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953567416) (lf 666609717040283660) (lf 12953567416) (lf 12953567416)) (node (lf 16175177961) (lf 8560172030501967134728) (lf 16175177961) (lf 16175177961)) (node (lf 3416479) (lf 1044926379995136038) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 1080962877555081268) (lf 1098987168514752572) (lf 1597575)) (node (lf 12550791339) (lf 8053751848) (lf 12550791339) (lf 12550791339)) (node (lf 133605361344659) (lf 105014501277734) (lf 133605361344659) (lf 133605361344659)) (node (lf 139105067245805) (lf 909804096717406220) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 13624500363) (lf 138549404860500) (lf 13624500363) (lf 13624500363)) (node (lf 64324987412501) (lf 1135006070466347060) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990851) (lf 1062957277017636932) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 9002902902068126203924) (lf 3309861) (lf 3309861))) (node (node (lf 10537312389) (lf 79172890853392) (lf 10537312389) (lf 10537312389)) (node (lf 12953526453) (lf 981897974504931406) (lf 12953526453) (lf 12953526453)) (node (lf 16846266603) (lf 8707529810309797806088) (lf 16846266603) (lf 16846266603)) (node (lf 3342675) (lf 945846087875969060) (lf 3342675) (lf 3342675))) (node (node (lf 1269911) (lf 1134992876326420508) (lf 1269911) (lf 1269911)) (node (lf 125357547602052) (lf 909832137485139980) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846315699) (lf 1098953083654471688) (lf 16846315699) (lf 16846315699)) (node (lf 864780748316999696) (lf 8560181056392919564330) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 4630683653) (lf 107214866546746) (lf 8707755023276515573828) (lf 4630683653)) (node (lf 129753781928076) (lf 7084387489496965791790) (lf 129753781928076) (lf 129753781928076)) (node (lf 12544308438262509764628) (lf 1062954526829281322) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2023663) (lf 7231862348601457147924) (lf 2023663) (lf 2023663))) (node (node (lf 5301985295) (lf 6862891436130552741904) (lf 5301985295) (lf 5301985295)) (node (lf 134702322573461) (lf 864793388674187322) (lf 134702322573461) (lf 134702322573461)) (node (lf 15638241477) (lf 111063492952138) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 747687702123823140) (lf 3162419) (lf 3162419))) (node (node (lf 12416376969) (lf 819740897712603164) (lf 12416376969) (lf 12416376969)) (node (lf 9224227823600260169882) (lf 12818571356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980484331) (lf 7231871349203642138632) (lf 16980484331) (lf 16980484331)) (node (lf 3260771) (lf 9002776811174164250662) (lf 3260771) (lf 3260771))) (node (node (lf 1368227) (lf 95662343831592) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 860285395295158292) (lf 57729259970569) (lf 57729259970569)) (node (lf 134706416615604) (lf 6789140486433576091660) (lf 134706416615604) (lf 134706416615604)) (node (lf 864780749122306076) (lf 7748524321546269409330) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 4765048839) (lf 107215269298240) (lf 945864779573641286) (lf 4765048839)) (node (lf 1581201) (lf 7084369478396991160372) (lf 1581201) (lf 1581201)) (node (lf 6241869909) (lf 882806688410271800) (lf 6241869909) (lf 6241869909)) (node (lf 3326211) (lf 801722101559345172) (lf 3326211) (lf 3326211))) (node (node (lf 9731940489) (lf 1080943082922639376) (lf 9731940489) (lf 9731940489)) (node (lf 93694038668630720082395158) (lf 981890277923422272) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577798375) (lf 127550328922204) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 828752495416639524) (lf 3350935) (lf 3350935))) (node (node (lf 12550627475) (lf 9297942725255005323292) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 882780300131205128) (lf 532543) (lf 532543)) (node (lf 16040943791) (lf 828737102253850632) (lf 16040943791) (lf 16040943791)) (node (lf 3178869) (lf 891803990382575654) (lf 3178869) (lf 3178869))) (node (node (lf 30239724199943) (lf 100061195714600) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315480645) (lf 1044916484390510612) (lf 7315480645) (lf 7315480645)) (node (lf 13872528070710259515496) (lf 747674510131773452) (lf 13872528070710259515496) (lf 13872528070710259515496)) (node (lf 98966985670696) (lf 1098979471933276216) (lf 98966985670696) (lf 98966985670696))))) (node (node (node (node (lf 548869) (lf 95668451049518) (lf 8707908139066776682552) (lf 548869)) (node (lf 57727112224777) (lf 5771952168) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071970524325265550) (lf 1062954526426628132) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 68727732084845) (lf 1062926485121630220) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5033271307) (lf 113262784577614) (lf 1099005860212703324) (lf 5033271307)) (node (lf 8929061900174174208146) (lf 1080962874132201524) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1892581) (lf 129755190755388) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 1062930883168141332) (lf 3375389) (lf 3375389))) (node (node (lf 14161436819) (lf 837748701165731856) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558569) (lf 119852807913544) (lf 35737953558569) (lf 35737953558569)) (node (lf 131957033582820) (lf 8707493781512778776584) (lf 131957033582820) (lf 131957033582820)) (node (lf 3539273) (lf 8560172045895129923620) (lf 3539273) (lf 3539273))) (node (node (lf 86321998758028) (lf 9297996768450533867548) (lf 86321998758028) (lf 86321998758028)) (node (lf 680003) (lf 747674510333100044) (lf 680003) (lf 680003)) (node (lf 7852679251) (lf 891787499184635912) (lf 7852679251) (lf 7852679251)) (node (lf 3383707) (lf 9003074048749571244070) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335443) (lf 864791194952532022) (lf 1044950569250865212) (lf 1335443)) (node (lf 15772115115) (lf 1080983764853276712) (lf 15772115115) (lf 15772115115)) (node (lf 1089990970752647314) (lf 1062954526560845862) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980590828) (lf 945832893736435724) (lf 16980590828) (lf 16980590828))) (node (node (lf 1946296333) (lf 131954482479190) (lf 1946296333) (lf 1946296333)) (node (lf 31339638464533) (lf 864791188845625398) (lf 31339638464533) (lf 31339638464533)) (node (lf 7315726437) (lf 909835989198389318) (lf 7315726437) (lf 7315726437)) (node (lf 3309863) (lf 945837291782946836) (lf 3309863) (lf 3309863))) (node (node (lf 1237015) (lf 79170609250320) (lf 1237015) (lf 1237015)) (node (lf 33539064487963) (lf 131949449314388) (lf 33539064487963) (lf 33539064487963)) (node (lf 16040943787) (lf 6789140484234552836104) (lf 16040943787) (lf 16040943787)) (node (lf 3490135) (lf 1098968476817260580) (lf 3490135) (lf 3490135))) (node (node (lf 1564823) (lf 85769960718364) (lf 1564823) (lf 1564823)) (node (lf 98530627489893313900199942) (lf 105012756447244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68727597867093) (lf 6051198665889813790732) (lf 68727597867093) (lf 68727597867093)) (node (lf 107212048072720) (lf 9002839868166017318962) (lf 107212048072720) (lf 107212048072720)))) (node (node (node (lf 11074084997) (lf 107214866661434) (lf 8707773037675025088580) (lf 11074084997)) (node (lf 11142328850567594852390) (lf 864786791604420654) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1794139) (lf 882810542271004722) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 8560027921910960783380) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892706443) (lf 702640712344371216) (lf 13892706443) (lf 13892706443)) (node (lf 134702322458773) (lf 927843783054786618) (lf 134702322458773) (lf 134702322458773)) (node (lf 15906676901) (lf 1062960575552520266) (lf 15906676901) (lf 15906676901)) (node (lf 3359031) (lf 8560036937906308562980) (lf 3359031) (lf 3359031))) (node (node (lf 1220745) (lf 85767544438812) (lf 1220745) (lf 1220745)) (node (lf 33539064504349) (lf 666607518017028104) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135039063399416036) (lf 8707610875103090622472) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3211625) (lf 7453286337776762372134) (lf 3211625) (lf 3211625))) (node (node (lf 29139809902597) (lf 1135002771930857512) (lf 29139809902597) (lf 29139809902597)) (node (lf 6107553867) (lf 105013293056020) (lf 6107553867) (lf 6107553867)) (node (lf 8121147507) (lf 738667310877016076) (lf 8121147507) (lf 8121147507)) (node (lf 927848736091652124) (lf 9002920932959310135346) (lf 927848736091652124) (lf 927848736091652124)))) (node (node (node (lf 13355786375) (lf 981891934036115520) (lf 1062958370959097926) (lf 13355786375)) (node (lf 1466419) (lf 7084387492795500675124) (lf 1466419) (lf 1466419)) (node (lf 6241869853) (lf 945860937456959544) (lf 6241869853) (lf 6241869853)) (node (lf 3293449) (lf 8560090972305744085012) (lf 3293449) (lf 3293449))) (node (node (lf 1204243) (lf 783705504831881232) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 105558888316992) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040911015) (lf 1062977068226936936) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 828752497564123172) (lf 3473729) (lf 3473729))) (node (node (lf 14698373275) (lf 810733699665920028) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 909801897895477256) (lf 1581247) (lf 1581247)) (node (lf 8855513644349823500462) (lf 8560117987306438590472) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3252619) (lf 1062940778772791334) (lf 3252619) (lf 3252619))) (node (node (lf 100617059360903) (lf 1135007169977434152) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315480589) (lf 860278799299035172) (lf 7315480589) (lf 7315480589)) (node (lf 13872528070710259417144) (lf 7231889365801174908940) (lf 13872528070710259417144) (lf 13872528070710259417144)) (node (lf 107215269134376) (lf 882806688208945208) (lf 107215269134376) (lf 107215269134376))))) (node (node (node (node (lf 1106053) (lf 1080959579020197934) (lf 909834881834975292) (lf 1106053)) (node (lf 10920940896786378424328) (lf 138546787188776) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16107815056) (lf 860280998456541222) (lf 16107815056) (lf 16107815056)) (node (lf 68727329366077) (lf 7748515293456293724172) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 9597722763) (lf 113262784872526) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579237) (lf 981883680853753908) (lf 31339638579237) (lf 31339638579237)) (node (lf 1876131) (lf 909834889686761540) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 7748515297854340235284) (lf 3490077) (lf 3490077))) (node (node (lf 10182981046450943836164) (lf 864770299064221712) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023605) (lf 8053768264) (lf 66524816023605) (lf 66524816023605)) (node (lf 16108036324) (lf 6567707497755597504520) (lf 16108036324) (lf 16108036324)) (node (lf 3391821) (lf 891802892347424804) (lf 3391821) (lf 3391821))) (node (node (lf 10537304204) (lf 864776898415689756) (lf 10537304204) (lf 10537304204)) (node (lf 1728707) (lf 860288693293219852) (lf 1728707) (lf 1728707)) (node (lf 7718199347) (lf 8560199052099731406856) (lf 7718199347) (lf 7718199347)) (node (lf 3539327) (lf 7231952432688632627242) (lf 3539327) (lf 3539327)))) (node (node (node (lf 872488965) (lf 981884785264377910) (lf 134148203970620) (lf 872488965)) (node (lf 1941675) (lf 138546787581992) (lf 1941675) (lf 1941675)) (node (lf 51132995624981) (lf 860288695306485802) (lf 51132995624981) (lf 51132995624981)) (node (lf 1056879) (lf 1098955282677727244) (lf 1056879) (lf 1056879))) (node (node (lf 10537246853) (lf 119859854639194) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299813) (lf 100063611781174) (lf 64325524299813) (lf 64325524299813)) (node (lf 7852630117) (lf 108858027245638) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 1062930883168403476) (lf 3244331) (lf 3244331))) (node (node (lf 1237139) (lf 79172890968080) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550600218) (lf 138546787582038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224444023324234301610) (lf 7453223270889304653832) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490139) (lf 6567806593440074252326) (lf 3490139) (lf 3490139))) (node (node (lf 4362346525) (lf 981870488727535644) (lf 4362346525) (lf 4362346525)) (node (lf 127007486173319) (lf 1062954524816015372) (lf 127007486173319) (lf 127007486173319)) (node (lf 112434676557187077582389300) (lf 666609714691473420) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 1134996725959720976) (lf 1062947375842558002) (lf 1134996725959720976) (lf 1134996725959720976)))) (node (node (node (lf 13221601413) (lf 1080971125435793466) (lf 1044942872669552708) (lf 13221601413)) (node (lf 16040452267) (lf 95663283666990) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825607806998102042) (lf 945860937054306354) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8657969217) (lf 6789149498030877360148) (lf 8657969217) (lf 8657969217))) (node (node (lf 7600842263877932630150) (lf 702640714760290320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098977826827436180) (lf 1080966172667183162) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003074085041038983332) (lf 115461539463250) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522871) (lf 6789203550022498926628) (lf 3522871) (lf 3522871))) (node (node (lf 1269787) (lf 85769960357916) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 747672311309844488) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584210991) (lf 7453250292487068925960) (lf 7584210991) (lf 7584210991)) (node (lf 3244397) (lf 9002812839971183280166) (lf 3244397) (lf 3244397))) (node (node (lf 10773348921001831055364) (lf 98960878764072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829174300683) (lf 891817739512496148) (lf 58829174300683) (lf 58829174300683)) (node (lf 7986798647) (lf 6272640659568023879692) (lf 7986798647) (lf 7986798647)) (node (lf 981874339434151964) (lf 1098976173398655026) (lf 981874339434151964) (lf 981874339434151964)))) (node (node (node (lf 13355901063) (lf 1135012670153392192) (lf 9003074066341757288518) (lf 13355901063)) (node (lf 92484965266054652776169490) (lf 9297996781644673400884) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 68725718556701) (lf 1044936275599810616) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293453) (lf 7305739396888977145876) (lf 3293453) (lf 3293453))) (node (node (lf 3422740499) (lf 9297942718657935556624) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669479) (lf 1135012667535818816) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076870068535266164902) (lf 1099008064269221996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178821) (lf 882795691481989156) (lf 3178821) (lf 3178821))) (node (node (lf 33537319477269) (lf 9297969746852769595420) (lf 33537319477269) (lf 33537319477269)) (node (lf 1581121) (lf 74773166784520) (lf 1581121) (lf 1581121)) (node (lf 1657386792662171752) (lf 909801896486076424) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3449251) (lf 8560172046994641551398) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981531652258) (lf 102260353220648) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315628045) (lf 105014366797860) (lf 7315628045) (lf 7315628045)) (node (lf 8389615675) (lf 8707664920497642422284) (lf 8389615675) (lf 8389615675)) (node (lf 119857706909736) (lf 891813887463702584) (lf 119857706909736) (lf 119857706909736))))) (node (node (node (node (lf 1597573) (lf 837768497676632116) (lf 1062957271447273532) (lf 1597573)) (node (lf 10994520702000933650442) (lf 1135020364117164072) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 102158438020456222141603906) (lf 105014501015590) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 114852675792889672658419772) (lf 9002893890470824935436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 11476787339) (lf 119857706909780) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834773) (lf 98964100268084) (lf 33538661834773) (lf 33538661834773)) (node (lf 1892515) (lf 107764958068804) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 9002893894868871446548) (lf 3178789) (lf 3178789))) (node (node (lf 10182981059645553156100) (lf 9298023783451228373008) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 94300641436780481776877608) (lf 1135039055815114824) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 7449960491) (lf 7305577260705321746440) (lf 7449960491) (lf 7449960491)) (node (lf 3162451) (lf 909817290856939556) (lf 3162451) (lf 3162451))) (node (node (lf 221207) (lf 85767678918684) (lf 221207) (lf 221207)) (node (lf 15302435010) (lf 882810539720867852) (lf 15302435010) (lf 15302435010)) (node (lf 16443662515) (lf 8560235080896750436360) (lf 16443662515) (lf 16443662515)) (node (lf 783715955024183312) (lf 7305793452179133595690) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 1409392645) (lf 1135007172595253302) (lf 7453376426261984362564) (lf 1409392645)) (node (lf 1351821) (lf 810743596075876398) (lf 1351821) (lf 1351821)) (node (lf 64327672045637) (lf 891817740988891178) (lf 64327672045637) (lf 64327672045637)) (node (lf 115457138689183988937637950) (lf 6125057704176870785044) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140973575) (lf 138551552344184) (lf 1140973575) (lf 1140973575)) (node (lf 101716973740181) (lf 100063611879478) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852564517) (lf 1062958370959122502) (lf 7852564517) (lf 7852564517)) (node (lf 3440943) (lf 9003074038853966594068) (lf 3440943) (lf 3440943))) (node (node (lf 12282159239) (lf 9298239956233342550032) (lf 12282159239) (lf 12282159239)) (node (lf 855786745484361882) (lf 105013293342740) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8389533805) (lf 9002749773083725561864) (lf 8389533805) (lf 8389533805)) (node (lf 3318163) (lf 7748398214159633039398) (lf 3318163) (lf 3318163))) (node (node (lf 319523) (lf 1134992876326813724) (lf 319523) (lf 319523)) (node (lf 126457193447558) (lf 860277698713649172) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104664461493) (lf 8559955859918876213260) (lf 139104664461493) (lf 139104664461493)) (node (lf 878297595318222876) (lf 882803389674061874) (lf 878297595318222876) (lf 878297595318222876)))) (node (node (node (lf 7231862348606289805445) (lf 107215269199936) (lf 9003056050843736145988) (lf 7231862348606289805445)) (node (lf 8781505959233624260750) (lf 1135002771931185198) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410617757850) (lf 1062954527366152242) (lf 120410617757850) (lf 120410617757850)) (node (lf 3219847) (lf 8560036929110215540756) (lf 3219847) (lf 3219847))) (node (node (lf 1224996691971784716) (lf 837748699420753936) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 31339772698647) (lf 1135009369001230394) (lf 31339772698647) (lf 31339772698647)) (node (lf 7449927719) (lf 1062964973599031378) (lf 7449927719) (lf 7449927719)) (node (lf 3440955) (lf 7748434241857140441124) (lf 3440955) (lf 3440955))) (node (node (lf 10537361555) (lf 783712102706954268) (lf 10537361555) (lf 10537361555)) (node (lf 11658900736126696767540) (lf 860288693024784392) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16175194343) (lf 7305712368694143107080) (lf 16175194343) (lf 16175194343)) (node (lf 3457393) (lf 8560118003799113007142) (lf 3457393) (lf 3457393))) (node (node (lf 15369412773) (lf 1135006070465789992) (lf 15369412773) (lf 15369412773)) (node (lf 1053955576127045770) (lf 945837291984273428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 135805928259766) (lf 7231871351402665394188) (lf 135805928259766) (lf 135805928259766)) (node (lf 107212853674012) (lf 882806686598266936) (lf 107212853674012) (lf 107212853674012)))) (node (node (node (lf 40134926016521) (lf 13086916680) (lf 1098989367538188362) (lf 40134926016521)) (node (lf 102816619602099) (lf 8043645206227906461748) (lf 102816619602099) (lf 102816619602099)) (node (lf 778327) (lf 107764957872188) (lf 778327) (lf 778327)) (node (lf 3457297) (lf 8560117993903508357140) (lf 3457297) (lf 3457297))) (node (node (lf 10134659219) (lf 810727103401459728) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 1135012667536113728) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66528037642313) (lf 6124949611188743929864) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 90166127984676) (lf 3342661) (lf 3342661))) (node (node (lf 51131384569877) (lf 819740899725983772) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806492703664705601592) (lf 1062924286098661384) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132507192107241) (lf 1098953083654209544) (lf 132507192107241) (lf 132507192107241)) (node (lf 3187075) (lf 7748542329347709157414) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174565) (lf 105557948629032) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322920488879339945998) (lf 891802892548751396) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980599003) (lf 7453313345080875483148) (lf 16980599003) (lf 16980599003)) (node (lf 810743601377476654) (lf 909828285973217336) (lf 810743601377476654) (lf 810743601377476654)))))) (node (node (node (node (node (lf 90117) (lf 95668450951214) (lf 1044936275599786040) (lf 90117)) (node (lf 57727112241161) (lf 1135012667535654952) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 90166329573412) (lf 16040714439) (lf 16040714439)) (node (lf 16846119099) (lf 891789696731414540) (lf 16846119099) (lf 16846119099))) (node (node (lf 1138699) (lf 138549404860488) (lf 9003056058540317540434) (lf 1138699)) (node (lf 6863008549520194945170) (lf 98961684234292) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 942183) (lf 12818546748) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 909808493555843092) (lf 3277077) (lf 3277077))) (node (node (lf 14161207443) (lf 819734302656217104) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558581) (lf 113257751363656) (lf 35737953558581) (lf 35737953558581)) (node (lf 108807456308923179341512744) (lf 7453115184498247565320) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342663) (lf 7453367401470543560740) (lf 3342663) (lf 3342663))) (node (node (lf 85837127663780156267462668) (lf 837755298235498524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 860277698176778252) (lf 565315) (lf 565315)) (node (lf 1974509) (lf 8707745983091911983112) (lf 1974509) (lf 1974509)) (node (lf 3506557) (lf 1098969576328888358) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1204363) (lf 1135006073083625524) (lf 111056849027132) (lf 1204363)) (node (lf 11745452171) (lf 138546787287080) (lf 11745452171) (lf 11745452171)) (node (lf 133055538421954) (lf 91265841201190) (lf 133055538421954) (lf 133055538421954)) (node (lf 139105000128748) (lf 8560199054298754662412) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1155085) (lf 138551552344148) (lf 1155085) (lf 1155085)) (node (lf 33538930286629) (lf 7084387493895012302902) (lf 33538930286629) (lf 33538930286629)) (node (lf 1990819) (lf 1062957271447494724) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 909808494763917332) (lf 3326245) (lf 3326245))) (node (node (lf 12147990677) (lf 1134986279256653840) (lf 12147990677) (lf 12147990677)) (node (lf 105565532897460) (lf 9298239990318203011150) (lf 105565532897460) (lf 105565532897460)) (node (lf 15906726091) (lf 9002677715489687502856) (lf 15906726091) (lf 15906726091)) (node (lf 3424597) (lf 9002956954059747770404) (lf 3424597) (lf 3424597))) (node (node (lf 1269903) (lf 927827290783072284) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 909804096918732812) (lf 1630279) (lf 1630279)) (node (lf 16309182643) (lf 8707908112678497615880) (lf 16309182643) (lf 16309182643)) (node (lf 878307490117713936) (lf 8707908131370195288106) (lf 878307490117713936) (lf 878307490117713936)))) (node (node (node (lf 4630814725) (lf 927843788759089210) (lf 9002902928456405270596) (lf 4630814725)) (node (lf 1433647) (lf 837765193840148526) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 1098983323848310826) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1958079) (lf 7305649324896429572116) (lf 1958079) (lf 1958079))) (node (node (lf 9731956875) (lf 7084252365015470014480) (lf 9731956875) (lf 9731956875)) (node (lf 101716973625493) (lf 8855301948771138011194) (lf 101716973625493) (lf 101716973625493)) (node (lf 15638241445) (lf 111057050501194) (lf 15638241445) (lf 15638241445)) (node (lf 3227955) (lf 7231871364596804927524) (lf 3227955) (lf 3227955))) (node (node (lf 1237129) (lf 837755296490520604) (lf 1237129) (lf 1237129)) (node (lf 35738222026805) (lf 860264503768612872) (lf 35738222026805) (lf 35738222026805)) (node (lf 16175177957) (lf 7453232278088559411208) (lf 16175177957) (lf 16175177957)) (node (lf 3309923) (lf 6789203551122010554406) (lf 3309923) (lf 3309923))) (node (node (lf 1400995) (lf 927837185984806952) (lf 1400995) (lf 1400995)) (node (lf 1477237857281687560) (lf 801722103908155412) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1135041812513980596) (lf 738667308729532428) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 878307490923020316) (lf 8560181060790966075442) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 9597689991) (lf 105564055715904) (lf 8560235114981610897478) (lf 9597689991)) (node (lf 1974465) (lf 819754093060210740) (lf 1974465) (lf 1974465)) (node (lf 68725718605909) (lf 891817741928415288) (lf 68725718605909) (lf 68725718605909)) (node (lf 3350935) (lf 7231925398996240449556) (lf 3350935) (lf 3350935))) (node (node (lf 9731940489) (lf 79172890591248) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 1080969471201968192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15638257863) (lf 129755190755420) (lf 15638257863) (lf 15638257863)) (node (lf 3375425) (lf 7231952429390097743908) (lf 3375425) (lf 3375425))) (node (node (lf 14698111123) (lf 6715425576528734748700) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 891817738707189768) (lf 516155) (lf 516155)) (node (lf 16040911055) (lf 7231952413996934955016) (lf 16040911055) (lf 16040911055)) (node (lf 3277173) (lf 909818389160493094) (lf 3277173) (lf 3277173))) (node (node (lf 56628540203047) (lf 100061329932328) (lf 56628540203047) (lf 56628540203047)) (node (lf 5033730061) (lf 1062954525352886292) (lf 5033730061) (lf 5033730061)) (node (lf 113643749955258445950943288) (lf 8560036924712169029644) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 100066497314856) (lf 7305793459875714990136) (lf 100066497314856) (lf 100066497314856))))) (node (node (node (node (lf 155655) (lf 107214061338670) (lf 9003056044246666379320) (lf 155655)) (node (lf 57728185999369) (lf 119852807815208) (lf 57728185999369) (lf 57728185999369)) (node (lf 1974479) (lf 1062939679261450276) (lf 1974479) (lf 1974479)) (node (lf 70926889558125) (lf 1098955282677465100) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2885902347) (lf 113262784593998) (lf 1099008059235991644) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 98964100153396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925349) (lf 129749620613180) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 1098959680723976212) (lf 3391773) (lf 3391773))) (node (node (lf 1220629) (lf 9297996761853464100880) (lf 1220629) (lf 1220629)) (node (lf 66524816023607) (lf 131948912214088) (lf 66524816023607) (lf 66524816023607)) (node (lf 131957033582820) (lf 9002641686692668473352) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162443) (lf 8707745998485074772004) (lf 3162443) (lf 3162443))) (node (node (lf 86321998758028) (lf 864776895194464284) (lf 86321998758028) (lf 86321998758028)) (node (lf 1614019) (lf 860280996711710732) (lf 1614019) (lf 1614019)) (node (lf 7852679219) (lf 8707754990291166740488) (lf 7852679219) (lf 7852679219)) (node (lf 3408255) (lf 7231925411090868355114) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597587) (lf 100066497462326) (lf 1098993765584617532) (lf 1597587)) (node (lf 8633913991695749628042) (lf 119854821228584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1089990970752647314) (lf 1062940778773078054) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980541676) (lf 8560235083095773691916) (lf 16980541676) (lf 16980541676))) (node (node (lf 9887580933094851559428) (lf 13087211606) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325255864357) (lf 864791189650931766) (lf 64325255864357) (lf 64325255864357)) (node (lf 7852597349) (lf 945864786217418822) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 8560235087493820203028) (lf 3326247) (lf 3326247))) (node (node (lf 3691175955) (lf 1080943082922999824) (lf 3691175955) (lf 3691175955)) (node (lf 33539064422427) (lf 1135039055815114836) (lf 33539064422427) (lf 33539064422427)) (node (lf 16846250187) (lf 738665109706276872) (lf 16846250187) (lf 16846250187)) (node (lf 3359067) (lf 8707908128071660404772) (lf 3359067) (lf 3359067))) (node (node (lf 1564815) (lf 1134992876326518812) (lf 1564815) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 76972190040076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727597867061) (lf 6124985642184786214924) (lf 68727597867061) (lf 68727597867061)) (node (lf 1080953530431176720) (lf 882803388063383602) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 13221568645) (lf 981886984287633466) (lf 945863680062013508) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 95663149350958) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 67626072694811) (lf 882803389875388466) (lf 67626072694811) (lf 67626072694811)) (node (lf 8658067521) (lf 8707601874500905631764) (lf 8658067521) (lf 8658067521))) (node (node (lf 11745222791) (lf 702640712478588944) (lf 11745222791) (lf 11745222791)) (node (lf 828761849185206420) (lf 102260219117626) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 16443547845) (lf 1062960569982378058) (lf 16443547845) (lf 16443547845)) (node (lf 3408183) (lf 8707610890496253411364) (lf 3408183) (lf 3408183))) (node (node (lf 1515669) (lf 85767678656540) (lf 1515669) (lf 1515669)) (node (lf 68723570860085) (lf 860277697908342792) (lf 68723570860085) (lf 68723570860085)) (node (lf 1957999) (lf 9002758780282980319240) (lf 1957999) (lf 1957999)) (node (lf 3309929) (lf 801731999311478822) (lf 3309929) (lf 3309929))) (node (node (lf 55528894308389) (lf 819754091852234792) (lf 55528894308389) (lf 55528894308389)) (node (lf 7181295691) (lf 81370236289044) (lf 7181295691) (lf 7181295691)) (node (lf 8121147479) (lf 8560027917512914272268) (lf 8121147479) (lf 8121147479)) (node (lf 89620667334684) (lf 945853784457363506) (lf 89620667334684) (lf 89620667334684)))) (node (node (node (lf 11208351879) (lf 1080969474624847936) (lf 1098987168514932806) (lf 11208351879)) (node (lf 32439284441139) (lf 837768491569725492) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725718605853) (lf 105015709237304) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326217) (lf 9002812830075578630164) (lf 3326217) (lf 3326217))) (node (node (lf 1543675923) (lf 783705505637187600) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 981890277923520576) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577781959) (lf 1062977062656868447) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 8560118002699601379364) (lf 3506497) (lf 3506497))) (node (node (lf 8043618171440365453450) (lf 810733700471226396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 945860934235734024) (lf 1564859) (lf 1564859)) (node (lf 1974385) (lf 8707691939896383438856) (lf 1974385) (lf 1974385)) (node (lf 3375481) (lf 1098969576328626214) (lf 3375481) (lf 3375481))) (node (node (lf 127005875364007) (lf 864793387331960872) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628101) (lf 860280998322323492) (lf 7315628101) (lf 7315628101)) (node (lf 13872528070710125199416) (lf 7231925394598193938444) (lf 13872528070710125199416) (lf 13872528070710125199416)) (node (lf 13086818344) (lf 8560172056890246201400) (lf 13086818344) (lf 13086818344))))) (node (node (node (node (lf 1138821) (lf 95668451344430) (lf 945863679390810172) (lf 1138821)) (node (lf 1400875) (lf 113255335444520) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 860285396503117862) (lf 1728595) (lf 1728595)) (node (lf 68727329235005) (lf 882782498953134092) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10403029131) (lf 1135020366734786638) (lf 10403029131) (lf 10403029131)) (node (lf 31339638579221) (lf 1080962874132299828) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925351) (lf 909834883244310596) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 882786896999645204) (lf 3522845) (lf 3522845))) (node (node (lf 10182981059645553156114) (lf 8043645186436697161744) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 66524279119913) (lf 138546787303496) (lf 66524279119913) (lf 66524279119913)) (node (lf 1925227) (lf 6789068426640514777096) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 8560181053094384680996) (lf 3359055) (lf 3359055))) (node (node (lf 270363) (lf 9298023790048298139676) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 828739303625916428) (lf 1613893) (lf 1613893)) (node (lf 16577896691) (lf 8707773004689676255240) (lf 16577896691) (lf 16577896691)) (node (lf 10939293736) (lf 828755796099006506) (lf 10939293736) (lf 10939293736)))) (node (node (node (lf 1409359877) (lf 981891933365026870) (lf 1062977062656868412) (lf 1409359877)) (node (lf 11476967565) (lf 6862999539014284247086) (lf 11476967565) (lf 11476967565)) (node (lf 64327135158341) (lf 93464864194602) (lf 64327135158341) (lf 64327135158341)) (node (lf 1007735) (lf 8707908114877520871436) (lf 1007735) (lf 1007735))) (node (node (lf 702640716170477700) (lf 1135026963804553306) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325524299797) (lf 1135007169977581622) (lf 64325524299797) (lf 64325524299797)) (node (lf 7315693637) (lf 1044943978019749958) (lf 7315693637) (lf 7315693637)) (node (lf 3260715) (lf 1098959680724238356) (lf 3260715) (lf 3260715))) (node (node (lf 1237127) (lf 1134986279256768528) (lf 1237127) (lf 1237127)) (node (lf 102816351084699) (lf 1080983765390327898) (lf 102816351084699) (lf 102816351084699)) (node (lf 1941613) (lf 738665111853760520) (lf 1941613) (lf 1941613)) (node (lf 3539291) (lf 6789167522324991524902) (lf 3539291) (lf 3539291))) (node (node (lf 4362346513) (lf 9298140883638609985564) (lf 4362346513) (lf 4362346513)) (node (lf 126457663250626) (lf 1062926485121916940) (lf 126457663250626) (lf 126457663250626)) (node (lf 112434528969722038816768052) (lf 7231790286609372577804) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 1135014318145765392) (lf 1098976173398392882) (lf 1135014318145765392) (lf 1135014318145765392)))) (node (node (node (lf 11074183301) (lf 102265521111098) (lf 1062957271447470148) (lf 11074183301)) (node (lf 11745419407) (lf 1080959575597416494) (lf 11745419407) (lf 11745419407)) (node (lf 120410684874907) (lf 105015306584114) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 7231871355800711905300) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 9297861653864642740240) (lf 1187857) (lf 1187857)) (node (lf 1098979476296204436) (lf 102262635135034) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1892455) (lf 115455097012306) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 801730897652367396) (lf 3277113) (lf 3277113))) (node (node (lf 3959660571) (lf 1134992876326158364) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 860280996443275272) (lf 68723839311901) (lf 68723839311901)) (node (lf 7449960495) (lf 8560054936911655288840) (lf 7449960495) (lf 7449960495)) (node (lf 3285391) (lf 828753594928267302) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414891845003001860) (lf 98961684070440) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291233317385788735498) (lf 891794096455729172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 6567788564747913576460) (lf 7986667575) (lf 7986667575)) (node (lf 981891931620196380) (lf 8707908135768241799218) (lf 981891931620196380) (lf 981891931620196380)))) (node (node (node (lf 13356032135) (lf 1135014321366990912) (lf 945866978596896842) (lf 13356032135)) (node (lf 92487031319406406334308386) (lf 864790089333997620) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8389369885) (lf 1062954527768805432) (lf 8389369885) (lf 8389369885)) (node (lf 3375377) (lf 7453313349478921994260) (lf 3375377) (lf 3375377))) (node (node (lf 3422773267) (lf 6715425569931664982032) (lf 3422773267) (lf 3422773267)) (node (lf 100617327796375) (lf 1080969471202082880) (lf 100617327796375) (lf 100617327796375)) (node (lf 1908841) (lf 1099008059235991647) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 891802890870947876) (lf 3227973) (lf 3227973))) (node (node (lf 33537319477261) (lf 6863008536317934354460) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222010401) (lf 1044940126038065160) (lf 35738222010401) (lf 35738222010401)) (node (lf 1657395039200723052) (lf 74772965195784) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3473785) (lf 8707745999584586399782) (lf 3473785) (lf 3473785))) (node (node (lf 1035923583015338118) (lf 1080966172666970152) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495254456089526340) (lf 882810541331480612) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 8255135803) (lf 9002812825677532119052) (lf 8255135803) (lf 8255135803)) (node (lf 131952334995496) (lf 8560181064089500958776) (lf 131952334995496) (lf 131952334995496))))) (node (node (node (node (lf 1138823) (lf 864790095440904244) (lf 1098986069003108412) (lf 1138823)) (node (lf 10994736881380318601250) (lf 5772050472) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102157552558725185994768402) (lf 882810541465698342) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 114852675792889672658288700) (lf 891789698207891468) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13624270987) (lf 119859854393428) (lf 13624270987) (lf 13624270987)) (node (lf 64325524299827) (lf 981883682867068980) (lf 64325524299827) (lf 64325524299827)) (node (lf 1990891) (lf 107758515617860) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 891794096254402580) (lf 3195173) (lf 3195173))) (node (node (lf 10537312403) (lf 79170474934288) (lf 10537312403) (lf 10537312403)) (node (lf 106115288719541) (lf 138546787582024) (lf 106115288719541) (lf 106115288719541)) (node (lf 8255266859) (lf 7748299118475156291592) (lf 8255266859) (lf 8255266859)) (node (lf 3195219) (lf 8560199067492894195748) (lf 3195219) (lf 3195219))) (node (node (lf 221199) (lf 981870486714122268) (lf 221199) (lf 221199)) (node (lf 13222035588) (lf 882782499154460684) (lf 13222035588) (lf 13222035588)) (node (lf 16577880275) (lf 9002956938666584981512) (lf 16577880275) (lf 16577880275)) (node (lf 810737552788455440) (lf 882798991627550762) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 2483134469) (lf 864793393975787578) (lf 7748524331441874059332) (lf 2483134469)) (node (lf 1941669) (lf 810743598491795502) (lf 1941669) (lf 1941669)) (node (lf 51132995510293) (lf 945860936517435434) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 6567779561946705330196) (lf 2056439) (lf 2056439))) (node (node (lf 3154255887) (lf 702640709391581200) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025331) (lf 1080963974181027894) (lf 134702591025331) (lf 134702591025331)) (node (lf 6778560549) (lf 1098987173548294214) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 6272640672762163413028) (lf 3457327) (lf 3457327))) (node (node (lf 10134659209) (lf 1134986279257047056) (lf 10134659209) (lf 10134659209)) (node (lf 1126004372998078634) (lf 105014769737770) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 13429788193594314408036) (lf 6567788562548890320904) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3514795) (lf 765703202292449318) (lf 3514795) (lf 3514795))) (node (node (lf 352291) (lf 810743593928343592) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 860278798225293332) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554908754148) (lf 8707529812508821061644) (lf 138554908754148) (lf 138554908754148)) (node (lf 810737553593761820) (lf 8560172053591711318066) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 1105927) (lf 927847087293972544) (lf 9003074065242245660740) (lf 1105927)) (node (lf 1581231) (lf 1080959576134516782) (lf 1581231) (lf 1581231)) (node (lf 137453652033690) (lf 1098983324385181746) (lf 137453652033690) (lf 137453652033690)) (node (lf 3260675) (lf 8707610881700160389140) (lf 3260675) (lf 3260675))) (node (node (lf 1224996691971784712) (lf 864770297587630096) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424767508519) (lf 927847081589669952) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986798631) (lf 1062964968028889170) (lf 7986798631) (lf 7986798631)) (node (lf 3178813) (lf 8560090981101837107236) (lf 3178813) (lf 3178813))) (node (node (lf 10537361547) (lf 783712102841171996) (lf 10537361547) (lf 10537361547)) (node (lf 11658900734477227950108) (lf 828737104602660872) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16175194319) (lf 801715506637062152) (lf 16175194319) (lf 16175194319)) (node (lf 3482023) (lf 8707691956389057855526) (lf 3482023) (lf 3482023))) (node (node (lf 1026919682161262724) (lf 837769590141796392) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1053962173196812426) (lf 105013293318164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528440393833) (lf 7305658327697637818380) (lf 66528440393833) (lf 66528440393833)) (node (lf 1134996726765027356) (lf 101161244262456) (lf 1134996726765027356) (lf 1134996726765027356)))) (node (node (node (lf 9740061023700435124228) (lf 13086933064) (lf 8707908148962381332554) (lf 9740061023700435124228)) (node (lf 133602945179827) (lf 8855301945472603127860) (lf 133602945179827) (lf 133602945179827)) (node (lf 778319) (lf 107758515421244) (lf 778319) (lf 778319)) (node (lf 3490065) (lf 8707691946493453205524) (lf 3490065) (lf 3490065))) (node (node (lf 10403094675) (lf 8855247882485865283600) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 113255335444552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66528037642281) (lf 6789032397843495747592) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 1044925280483246116) (lf 3162439) (lf 3162439))) (node (node (lf 51131384569869) (lf 819740902141902876) (lf 51131384569869) (lf 51131384569869)) (node (lf 96718788228421268288241696) (lf 1098983321566609416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194345) (lf 7453367386077380771848) (lf 16175194345) (lf 16175194345)) (node (lf 3219847) (lf 8707773021182350671910) (lf 3219847) (lf 3219847))) (node (node (lf 22542605918217) (lf 105558753935400) (lf 22542605918217) (lf 22542605918217)) (node (lf 12322920488879339913230) (lf 909832139095752740) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980598971) (lf 828739303424589836) (lf 16980598971) (lf 16980598971)) (node (lf 819750800632234030) (lf 8707773031077955321912) (lf 819750800632234030) (lf 819750800632234030)))))) (node (node (node (node (node (lf 155653) (lf 107214061240366) (lf 1062950674377703480) (lf 155653)) (node (lf 31338833158153) (lf 113254932742184) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165199) (lf 1044940127917113380) (lf 13893165199) (lf 13893165199)) (node (lf 9298289549712696230074) (lf 76971988451340) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1812045835) (lf 138546787188803) (lf 9003074072938827055186) (lf 1812045835)) (node (lf 8929061901273753084066) (lf 98961818452020) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 942187) (lf 6376095804) (lf 942187) (lf 942187)) (node (lf 3293461) (lf 81370034962452) (lf 3293461) (lf 3293461))) (node (node (lf 12013756563) (lf 819734305072136208) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 1135020364117164104) (lf 31339772813353) (lf 31339772813353)) (node (lf 108807751456828358694338600) (lf 630578720796672008) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424585) (lf 7748515306650433257508) (lf 3424585) (lf 3424585))) (node (node (lf 85837127663781805736230924) (lf 8855274910680699322396) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 738667311078342668) (lf 581699) (lf 581699)) (node (lf 1974505) (lf 9002893888271801679880) (lf 1974505) (lf 1974505)) (node (lf 3539325) (lf 8707908129171172032550) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1335435) (lf 1135014320561684532) (lf 1062960569982206012) (lf 1335435)) (node (lf 15772016811) (lf 131948912230440) (lf 15772016811) (lf 15772016811)) (node (lf 119860928987282) (lf 1044940128051331110) (lf 119860928987282) (lf 119860928987282)) (node (lf 139105000128748) (lf 8707773006888699510796) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1140957195) (lf 119857706909782) (lf 1140957195) (lf 1140957195)) (node (lf 33538930286613) (lf 837769591886659638) (lf 33538930286613) (lf 33538930286613)) (node (lf 8929278100447367282850) (lf 1098986074036666436) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 8707773011286746021908) (lf 3162407) (lf 3162407))) (node (node (lf 12147925125) (lf 8043708236831480463376) (lf 12147925125) (lf 12147925125)) (node (lf 1531963) (lf 1080983764853276756) (lf 1531963) (lf 1531963)) (node (lf 15906726059) (lf 6125057697579801018376) (lf 15906726059) (lf 15906726059)) (node (lf 3408215) (lf 1044925280483508260) (lf 3408215) (lf 3408215))) (node (node (lf 1564827) (lf 981870486714220572) (lf 1564827) (lf 1564827)) (node (lf 47834058006599) (lf 945860934504169484) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007157) (lf 9003056017858387312648) (lf 2007157) (lf 2007157)) (node (lf 107212047974416) (lf 828760191998033970) (lf 107212047974416) (lf 107212047974416)))) (node (node (node (lf 9463472261) (lf 102265520816186) (lf 909834883042984004) (lf 9463472261)) (node (lf 25841409253391) (lf 9297996778346138517550) (lf 25841409253391) (lf 25841409253391)) (node (lf 12618104422856248573974) (lf 860288695843356722) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 137455464202430) (lf 7748371182666264117268) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 9731956871) (lf 702640711539064848) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025317) (lf 864793391090106426) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443613413) (lf 1044946177043005514) (lf 16443613413) (lf 16443613413)) (node (lf 3277107) (lf 7453232293481722200100) (lf 3277107) (lf 3277107))) (node (node (lf 1515671) (lf 864776894657396764) (lf 1515671) (lf 1515671)) (node (lf 35738222026781) (lf 630578720997998600) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980517101) (lf 747672311108517896) (lf 16980517101) (lf 16980517101)) (node (lf 3342691) (lf 801731997163995174) (lf 3342691) (lf 3342691))) (node (node (lf 1466531) (lf 95663149137960) (lf 1466531) (lf 1466531)) (node (lf 1477237857281671176) (lf 860288693830090772) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 138554908639412) (lf 7231862344203410636812) (lf 138554908639412) (lf 138554908639412)) (node (lf 89620667236380) (lf 9002902918560800620594) (lf 89620667236380) (lf 89620667236380)))) (node (node (node (lf 10134560903) (lf 107215269314624) (lf 9002956972751445442630) (lf 10134560903)) (node (lf 1974417) (lf 819754093865517108) (lf 1974417) (lf 1974417)) (node (lf 51133398294557) (lf 891813887665029176) (lf 51133398294557) (lf 51133398294557)) (node (lf 3178761) (lf 7305712375291212873748) (lf 3178761) (lf 3178761))) (node (node (lf 1187981) (lf 1134986279256391696) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855638) (lf 105561169920064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15638257831) (lf 129749620613212) (lf 15638257831) (lf 15638257831)) (node (lf 3408193) (lf 7305739405685070168100) (lf 3408193) (lf 3408193))) (node (node (lf 12550627467) (lf 6862999529118679597084) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 891787499385962504) (lf 516151) (lf 516151)) (node (lf 16040911023) (lf 7305739390291907379208) (lf 16040911023) (lf 16040911023)) (node (lf 3309941) (lf 91265639612454) (lf 3309941) (lf 3309941))) (node (node (lf 88859811084653856798556166) (lf 1080963973643681832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315628107) (lf 1062930883168428052) (lf 7315628107) (lf 7315628107)) (node (lf 13872528070710259515448) (lf 8707610877302113878028) (lf 13872528070710259515448) (lf 13872528070710259515448)) (node (lf 102265520603176) (lf 7453367412465659838520) (lf 102265520603176) (lf 102265520603176))))) (node (node (node (node (lf 155659) (lf 95668451065902) (lf 9003074058645175894072) (lf 155659)) (node (lf 10920940896786378440740) (lf 131948912115752) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1695889) (lf 1098983323445657636) (lf 1695889) (lf 1695889)) (node (lf 70926889558077) (lf 7305793435686459179020) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5033517067) (lf 981897981551394894) (lf 9003074085033454960744) (lf 5033517067)) (node (lf 1482805) (lf 1135006070465953844) (lf 1482805) (lf 1482805)) (node (lf 1990885) (lf 891820491177246788) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 7305793440084505690132) (lf 3440925) (lf 3440925))) (node (node (lf 46732801187861) (lf 864770298124697616) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279136297) (lf 8053751880) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638249700) (lf 6051198663690790535176) (lf 15638249700) (lf 15638249700)) (node (lf 3342667) (lf 9002893903664964468772) (lf 3342667) (lf 3342667))) (node (node (lf 10537353364) (lf 864776895999770652) (lf 10537353364) (lf 10537353364)) (node (lf 1630403) (lf 860285394758287372) (lf 1630403) (lf 1630403)) (node (lf 7986896947) (lf 9002902895471056437256) (lf 7986896947) (lf 7986896947)) (node (lf 3441023) (lf 7453286339975785627690) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7158066364012550996100) (lf 107214598209590) (lf 127550328897596) (lf 7158066364012550996100)) (node (lf 1400997) (lf 131949449314344) (lf 1400997) (lf 1400997)) (node (lf 51132995625029) (lf 1098983323579875366) (lf 51132995625029) (lf 51132995625029)) (node (lf 1056891) (lf 1044912086343974924) (lf 1056891) (lf 1056891))) (node (node (lf 10537246859) (lf 138551552344150) (lf 10537246859) (lf 10537246859)) (node (lf 64325255864341) (lf 864791192066850870) (lf 64325255864341) (lf 64325255864341)) (node (lf 7047258181) (lf 945864779774967878) (lf 7047258181) (lf 7047258181)) (node (lf 3424553) (lf 9002956945263654748180) (lf 3424553) (lf 3424553))) (node (node (lf 3691175943) (lf 79172890951696) (lf 3691175943) (lf 3691175943)) (node (lf 67624059232299) (lf 138546787582036) (lf 67624059232299) (lf 67624059232299)) (node (lf 16846250155) (lf 7231862342004387381256) (lf 16846250155) (lf 16846250155)) (node (lf 3391835) (lf 9003056033251550101540) (lf 3391835) (lf 3391835))) (node (node (lf 104463940632718) (lf 85769960734748) (lf 104463940632718) (lf 104463940632718)) (node (lf 98531217821732469624815622) (lf 1044940126306500620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528305913909) (lf 6567707499954620760076) (lf 66528305913909) (lf 66528305913909)) (node (lf 89619862323216) (lf 97862709379122) (lf 89619862323216) (lf 89619862323216)))) (node (node (node (lf 10000375941) (lf 981891933633462330) (lf 8560235113882099269700) (lf 10000375941)) (node (lf 11745452199) (lf 1135002771931070510) (lf 11745452199) (lf 11745452199)) (node (lf 104576584825608357357961242) (lf 891817741525762098) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034801) (lf 9002749779680795328532) (lf 8658034801) (lf 8658034801))) (node (node (lf 13892706439) (lf 8043483056850111528976) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319140) (lf 1080966172667084858) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16443547813) (lf 1098989372571549770) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 9002758795676143108132) (lf 3424567) (lf 3424567))) (node (node (lf 1515657) (lf 981870486713860124) (lf 1515657) (lf 1515657)) (node (lf 68723570860061) (lf 738665112055087112) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211051) (lf 7231889363602151653384) (lf 7584211051) (lf 7584211051)) (node (lf 3342697) (lf 8560090982201348735014) (lf 3342697) (lf 3342697))) (node (node (lf 10773132748219717271556) (lf 837768490630152232) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6107521035) (lf 882810540257738772) (lf 6107521035) (lf 6107521035)) (node (lf 8121147447) (lf 8707601870102859120652) (lf 8121147447) (lf 8121147447)) (node (lf 107212853379100) (lf 8560235103986494619698) (lf 107212853379100) (lf 107212853379100)))) (node (node (node (lf 13355835527) (lf 1080971125838446656) (lf 8707908146763358076998) (lf 13355835527)) (node (lf 32439284424723) (lf 837768492375031860) (lf 32439284424723) (lf 32439284424723)) (node (lf 8389369941) (lf 101161445851192) (lf 8389369941) (lf 8389369941)) (node (lf 3457291) (lf 828743699323617300) (lf 3457291) (lf 3457291))) (node (node (lf 3422724115) (lf 8855220860888101011472) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669491) (lf 1080969471202066496) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577781927) (lf 1099005865245966440) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 8707691955289546227748) (lf 3522881) (lf 3522881))) (node (node (lf 1286173) (lf 8855247889082935050268) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 945830694914506760) (lf 1564855) (lf 1564855)) (node (lf 13577380161132323242088) (lf 882780298319200264) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408249) (lf 7748515307749944885286) (lf 3408249) (lf 3408249))) (node (node (lf 127005875298439) (lf 102259413696552) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241689613) (lf 860285396368900132) (lf 6241689613) (lf 6241689613)) (node (lf 2056315) (lf 801717705660317708) (lf 2056315) (lf 2056315)) (node (lf 113260637044776) (lf 8707746009480191049784) (lf 113260637044776) (lf 113260637044776))))) (node (node (node (node (lf 1204357) (lf 1135002774548742190) (lf 107758314094652) (lf 1204357)) (node (lf 32438747488267) (lf 1080977167783411752) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033618231379) (lf 801731999512805414) (lf 50033618231379) (lf 50033618231379)) (node (lf 68726792364093) (lf 8560172032700990390284) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11476770955) (lf 1135020368882270286) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864371) (lf 98964100251700) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990887) (lf 945863686705791044) (lf 1990887) (lf 1990887)) (node (lf 3473695) (lf 8560172037099036901396) (lf 3473695) (lf 3473695))) (node (node (lf 10182981059645083369476) (lf 8855301925681393827856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 1135026961187029064) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315742795) (lf 666607515668217864) (lf 7315742795) (lf 7315742795)) (node (lf 3408207) (lf 8707755005684329529380) (lf 3408207) (lf 3408207))) (node (node (lf 270359) (lf 927827290380369948) (lf 270359) (lf 270359)) (node (lf 5704851525) (lf 105012756185100) (lf 5704851525) (lf 5704851525)) (node (lf 16846332147) (lf 9002920909869565952008) (lf 16846332147) (lf 16846332147)) (node (lf 734172510832263184) (lf 882798990016872490) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 2483101701) (lf 1080963977066709046) (lf 1099005860212703292) (lf 2483101701)) (node (lf 15906201765) (lf 7084360467899201519662) (lf 15906201765) (lf 15906201765)) (node (lf 46734814781461) (lf 882810541734133802) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007727) (lf 9003056020057410568204) (lf 1007727) (lf 1007727))) (node (node (lf 1171471) (lf 1135026965952036954) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 100061330178102) (lf 64324987297813) (lf 64324987297813)) (node (lf 7315693605) (lf 1044943972181205062) (lf 7315693605) (lf 7315693605)) (node (lf 3326251) (lf 8707908119275567382548) (lf 3326251) (lf 3326251))) (node (node (lf 1499287) (lf 981863891657768976) (lf 1499287) (lf 1499287)) (node (lf 138001260109979) (lf 1135026961187274842) (lf 138001260109979) (lf 138001260109979)) (node (lf 7584194667) (lf 8560027915313891016712) (lf 7584194667) (lf 7584194667)) (node (lf 3178845) (lf 7231889380094826070054) (lf 3178845) (lf 3178845))) (node (node (lf 1335331) (lf 1080949680529866780) (lf 1335331) (lf 1335331)) (node (lf 113263053914246) (lf 1098983321835044876) (lf 113263053914246) (lf 113263053914246)) (node (lf 112434676543674628493180980) (lf 7453151215494289850380) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 89620666974236) (lf 7305793456577180106802) (lf 89620666974236) (lf 89620666974236)))) (node (node (node (lf 13221666949) (lf 1135009371618508858) (lf 1098986069003305028) (lf 13221666949)) (node (lf 16040452263) (lf 95665565368366) (lf 16040452263) (lf 16040452263)) (node (lf 138003407790235) (lf 97862910967858) (lf 138003407790235) (lf 138003407790235)) (node (lf 3187075) (lf 7748380189865518874644) (lf 3187075) (lf 3187075))) (node (node (lf 10035172900632860393480) (lf 810727101253877776) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1499191) (lf 1135009369000935482) (lf 1499191) (lf 1499191)) (node (lf 7047274567) (lf 1044950575089516626) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 7305712384087305895972) (lf 3359035) (lf 3359035))) (node (node (lf 6107144219) (lf 6862972507520915324956) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 860285394489851912) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449731119) (lf 8707628889501600137224) (lf 7449731119) (lf 7449731119)) (node (lf 3375473) (lf 7231952430489609371686) (lf 3375473) (lf 3375473))) (node (node (lf 10773348927598900822020) (lf 1080962874132037672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1053962173398212802) (lf 909832138022010900) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577880247) (lf 6789149493632830849036) (lf 16577880247) (lf 16577880247)) (node (lf 1080953531236483100) (lf 9003056040948131495986) (lf 1080953531236483100) (lf 1080953531236483100)))) (node (node (node (lf 7305658333200028598407) (lf 113262784528456) (lf 1044946171204436042) (lf 7305658333200028598407)) (node (lf 92487031301390908245950482) (lf 7600923348458071916596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12839492372788973043740) (lf 1062950674377728056) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3408145) (lf 7748461254658811691028) (lf 3408145) (lf 3408145))) (node (node (lf 5570256915) (lf 7084360451406527102992) (lf 5570256915) (lf 5570256915)) (node (lf 135801968418983) (lf 1080969471739166784) (lf 135801968418983) (lf 135801968418983)) (node (lf 66527500755017) (lf 5460866824533992112136) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260741) (lf 909817289648865316) (lf 3260741) (lf 3260741))) (node (node (lf 33537050976269) (lf 7084369465202851627036) (lf 33537050976269) (lf 33537050976269)) (node (lf 70922862567481) (lf 1044909887320743944) (lf 70922862567481) (lf 70922862567481)) (node (lf 1657395039200723048) (lf 1044909887320457224) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506553) (lf 9002893904764476096550) (lf 3506553) (lf 3506553))) (node (node (lf 1035927981061849222) (lf 102262634922024) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1495245658788495372) (lf 882795693293994020) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16980599027) (lf 828739301277106188) (lf 16980599027) (lf 16980599027)) (node (lf 10939727912) (lf 8707755016679445807160) (lf 10939727912) (lf 10939727912))))) (node (node (node (node (lf 1204359) (lf 107214463991860) (lf 108857825738812) (lf 1204359)) (node (lf 10994736874783047434250) (lf 119852807913512) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020455122562727954) (lf 882796792805621798) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 114852675792889672121417788) (lf 8560181039900245147660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11476885643) (lf 131954482479188) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 1080962874669400116) (lf 29140480991253) (lf 29140480991253)) (node (lf 1925315) (lf 1044942878508122180) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 8560181044298291658772) (lf 3227941) (lf 3227941))) (node (node (lf 12147925139) (lf 79170609152016) (lf 12147925139) (lf 12147925139)) (node (lf 12416639157) (lf 981897974504915022) (lf 12416639157) (lf 12416639157)) (node (lf 7181262891) (lf 666607517815701512) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 8707773020082839044132) (lf 3277139) (lf 3277139))) (node (node (lf 188431) (lf 1080949679992668188) (lf 188431) (lf 188431)) (node (lf 125357547602052) (lf 891817738975625228) (lf 125357547602052) (lf 125357547602052)) (node (lf 16577880243) (lf 1044909887320719368) (lf 16577880243) (lf 16577880243)) (node (lf 819744752043212816) (lf 8560172049193664806954) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 4630618117) (lf 878307492936286266) (lf 891820484533469252) (lf 4630618117)) (node (lf 1941645) (lf 9297969756748374245422) (lf 1941645) (lf 1941645)) (node (lf 64327672045589) (lf 105014769713194) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056431) (lf 6789140490831622602772) (lf 2056431) (lf 2056431))) (node (node (lf 5301739535) (lf 6641530507245635469328) (lf 5301739535) (lf 5301739535)) (node (lf 99517816152213) (lf 1135007169977974838) (lf 99517816152213) (lf 99517816152213)) (node (lf 15906709733) (lf 1098987168514957382) (lf 15906709733) (lf 15906709733)) (node (lf 3506479) (lf 6567788577942053109796) (lf 3506479) (lf 3506479))) (node (node (lf 12416376981) (lf 783712100156768284) (lf 12416376981) (lf 12416376981)) (node (lf 1126004372998078618) (lf 107764958093380) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139104396091627) (lf 6789149491433807593480) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162467) (lf 8560054953404329705510) (lf 3162467) (lf 3162467))) (node (node (lf 417827) (lf 837765192095219752) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 747678908379611156) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135041812513980596) (lf 9002677717688710758412) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 819744752848519196) (lf 8707746006181656166450) (lf 819744752848519196) (lf 819744752848519196)))) (node (node (node (lf 2617319431) (lf 927848738507571264) (lf 909835982554611782) (lf 2617319431)) (node (lf 1433745) (lf 1135002771931463726) (lf 1433745) (lf 1433745)) (node (lf 137453651968154) (lf 105015708975160) (lf 137453651968154) (lf 137453651968154)) (node (lf 3285391) (lf 9002758786880050085908) (lf 3285391) (lf 3285391))) (node (node (lf 1224996691971768328) (lf 79169669365776) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 30239992635415) (lf 105558754000960) (lf 30239992635415) (lf 30239992635415)) (node (lf 6912794663) (lf 1098993770618060882) (lf 6912794663) (lf 6912794663)) (node (lf 3244349) (lf 8707664933691781955620) (lf 3244349) (lf 3244349))) (node (node (lf 12550643867) (lf 8855220867485170778140) (lf 12550643867) (lf 12550643867)) (node (lf 11658900736126696718364) (lf 105012487749640) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16175194287) (lf 8560090965708674318344) (lf 16175194287) (lf 16175194287)) (node (lf 3506545) (lf 9002839861568947552294) (lf 3506545) (lf 3506545))) (node (node (lf 1368103) (lf 864791188308672552) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 81370236551188) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926621122665) (lf 7453232280287582666764) (lf 70926621122665) (lf 70926621122665)) (node (lf 1135014318951071772) (lf 1044936275599523896) (lf 1135014318951071772) (lf 1135014318951071772)))) (node (node (node (lf 79791760605864921497911300) (lf 119859854393416) (lf 1044950569250947154) (lf 79791760605864921497911300)) (node (lf 102816485367955) (lf 864790092555223092) (lf 102816485367955) (lf 102816485367955)) (node (lf 876645) (lf 108864469516348) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 9002839851673342902292) (lf 3522833) (lf 3522833))) (node (node (lf 12013707411) (lf 810727105817378832) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 113255469662280) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 62129453998121) (lf 630578718649188360) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211591) (lf 1062939679261163556) (lf 3211591) (lf 3211591))) (node (node (lf 85837127537679366701088780) (lf 9297978754052024352796) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 1098953083654496264) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1974511) (lf 7748515291257270468616) (lf 1974511) (lf 1974511)) (node (lf 3375485) (lf 8707809049979369701414) (lf 3375485) (lf 3375485))) (node (node (lf 57727112241189) (lf 105558888153128) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893198023) (lf 945860936114782244) (lf 13893198023) (lf 13893198023)) (node (lf 16846315739) (lf 8560117989505461846028) (lf 16846315739) (lf 16846315739)) (node (lf 837765199141748782) (lf 945857082992246840) (lf 837765199141748782) (lf 837765199141748782)))))) (node (node (node (node (node (lf 286725) (lf 927837191689322542) (lf 1098979471933538360) (lf 286725)) (node (lf 57728185999397) (lf 5637734440) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040714383) (lf 1044925280483532836) (lf 16040714383) (lf 16040714383)) (node (lf 2072701) (lf 1044912086343712780) (lf 2072701) (lf 2072701))) (node (node (lf 2885787659) (lf 138551552344136) (lf 1062977062656868444) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 981883680853655604) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 106994141370981130044981282) (lf 127556167467068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 1044916484390223892) (lf 3326229) (lf 3326229))) (node (node (lf 14161240211) (lf 7084387473004291375120) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 5772050504) (lf 66524279136309) (lf 66524279136309)) (node (lf 131957033582820) (lf 8559919828922833928200) (lf 131957033582820) (lf 131957033582820)) (node (lf 3457353) (lf 882795693092667428) (lf 3457353) (lf 3457353))) (node (node (lf 86322065875085) (lf 837755300651417628) (lf 86322065875085) (lf 86322065875085)) (node (lf 614467) (lf 860278797688422412) (lf 614467) (lf 614467)) (node (lf 1990771) (lf 7453376393276635529224) (lf 1990771) (lf 1990771)) (node (lf 3359103) (lf 9003056034351061729318) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1597579) (lf 837769597188259894) (lf 1098989367538040892) (lf 1597579)) (node (lf 12550758539) (lf 138546787303464) (lf 12550758539) (lf 12550758539)) (node (lf 133055068520594) (lf 1044926379995160614) (lf 133055068520594) (lf 133055068520594)) (node (lf 16980590836) (lf 9002920912068589207564) (lf 16980590836) (lf 16980590836))) (node (node (lf 1946263563) (lf 119859854393430) (lf 1946263563) (lf 1946263563)) (node (lf 64325524332597) (lf 9297996782744185028662) (lf 64325524332597) (lf 64325524332597)) (node (lf 1876069) (lf 1098986069003329604) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 9002920916466635718676) (lf 3211559) (lf 3211559))) (node (node (lf 810733704834072708) (lf 9298086833846011674640) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064487979) (lf 1135026961187029076) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040943819) (lf 6567779555349635563528) (lf 16040943819) (lf 16040943819)) (node (lf 3424599) (lf 1062939679261425700) (lf 3424599) (lf 3424599))) (node (node (lf 1237135) (lf 1080949679992766492) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 945832893937762316) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528306159701) (lf 9003074032256896827400) (lf 66528306159701) (lf 66528306159701)) (node (lf 927848735286345744) (lf 7231952437086679138354) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 10000343173) (lf 107214866645050) (lf 8560199085085080240196) (lf 10000343173)) (node (lf 61026049810471) (lf 864786790799114286) (lf 61026049810471) (lf 61026049810471)) (node (lf 103367511432038389123694614) (lf 105015306321970) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8658067577) (lf 738671708923527188) (lf 8658067577) (lf 8658067577))) (node (node (lf 11745222795) (lf 7600761199080276983824) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025301) (lf 9298023806540972556346) (lf 134702591025301) (lf 134702591025301)) (node (lf 15906676933) (lf 1044946171204460618) (lf 15906676933) (lf 15906676933)) (node (lf 3309875) (lf 747687704271306788) (lf 3309875) (lf 3309875))) (node (node (lf 12416360585) (lf 85766739132444) (lf 12416360585) (lf 12416360585)) (node (lf 68723839311931) (lf 860268901815189512) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980484325) (lf 8560036922513145774088) (lf 16980484325) (lf 16980484325)) (node (lf 3178857) (lf 7231925408891845099558) (lf 3178857) (lf 3178857))) (node (node (lf 1351717) (lf 95665565057064) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 828743701672427540) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 7453223273088327909388) (lf 2023543) (lf 2023543)) (node (lf 107212853280796) (lf 7748542335944778924082) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 11208302727) (lf 981890282822516800) (lf 1044943972181180486) (lf 11208302727)) (node (lf 131954281660560) (lf 819754096281436212) (lf 131954281660560) (lf 131954281660560)) (node (lf 8389369947) (lf 909832140437930040) (lf 8389369947) (lf 8389369947)) (node (lf 3211529) (lf 801722103706828820) (lf 3211529) (lf 3211529))) (node (node (lf 1187977) (lf 6641611572038928285712) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407757334) (lf 1135012667535720512) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040911047) (lf 134148203995228) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 7453313358275015016484) (lf 3440961) (lf 3440961))) (node (node (lf 14698111115) (lf 7084360458003596869660) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 909832137216704520) (lf 516143) (lf 516143)) (node (lf 16040714415) (lf 828737104401334280) (lf 16040714415) (lf 16040714415)) (node (lf 3342709) (lf 1044926379994873894) (lf 3342709) (lf 3342709))) (node (node (lf 88859811120682653817520134) (lf 100063611633704) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241738765) (lf 1098983322371915796) (lf 6241738765) (lf 6241738765)) (node (lf 13872496543863466164280) (lf 9002758782482003574796) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 105564055535656) (lf 7748515317645549535288) (lf 105564055535656) (lf 105564055535656))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981880387217866798) (lf 891820483057057852) (lf 77978150488493595035746308)) (node (lf 10920940896786378440712) (lf 8053653544) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1974417) (lf 1098968476817285156) (lf 1974417) (lf 1974417)) (node (lf 68727329366109) (lf 7453367388276404027404) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 80396297311661228071944203) (lf 1080977173353726030) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 33538930286643) (lf 927840487338524724) (lf 33538930286643) (lf 33538930286643)) (node (lf 1876163) (lf 891820484734795844) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 7453367392674450538516) (lf 3473693) (lf 3473693))) (node (node (lf 10182836931262867980292) (lf 864770298930003984) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 138546787287112) (lf 35737953542185) (lf 35737953542185)) (node (lf 16108036326) (lf 6124985639985762959368) (lf 16108036326) (lf 16108036326)) (node (lf 3375437) (lf 7453376408669798318116) (lf 3375437) (lf 3375437))) (node (node (lf 10537353356) (lf 8855301932278463594524) (lf 10537353356) (lf 10537353356)) (node (lf 1663171) (lf 801717705861644300) (lf 1663171) (lf 1663171)) (node (lf 8255332403) (lf 909801897694150664) (lf 8255332403) (lf 8255332403)) (node (lf 3506559) (lf 801734198334734378) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1089541) (lf 100066497577014) (lf 129749620588604) (lf 1089541)) (node (lf 1400973) (lf 1135039055815114792) (lf 1400973) (lf 1400973)) (node (lf 64327672045651) (lf 860285396771553322) (lf 64327672045651) (lf 64327672045651)) (node (lf 1056887) (lf 1062926485121892364) (lf 1056887) (lf 1056887))) (node (node (lf 10537279629) (lf 1080983770423492698) (lf 10537279629) (lf 10537279629)) (node (lf 33538661720085) (lf 100061195862070) (lf 33538661720085) (lf 33538661720085)) (node (lf 7047258149) (lf 108864469696582) (lf 7047258149) (lf 7047258149)) (node (lf 3162411) (lf 1044916484390486036) (lf 3162411) (lf 3162411))) (node (node (lf 5838921751) (lf 1134986279256752144) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 131949449314390) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15772246187) (lf 7305649318299359805448) (lf 15772246187) (lf 15772246187)) (node (lf 3473755) (lf 9003074047650059616292) (lf 3473755) (lf 3473755))) (node (node (lf 2214830097) (lf 1134992876326535196) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 1044912086343999500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727329169461) (lf 6789068428839538032652) (lf 68727329169461) (lf 68727329169461)) (node (lf 107212048367632) (lf 1044932977064640562) (lf 107212048367632) (lf 107212048367632)))) (node (node (node (lf 11074117765) (lf 1080966176089964602) (lf 9002956971651933814852) (lf 11074117765)) (node (lf 11745452175) (lf 927837186387722286) (lf 11745452175) (lf 11745452175)) (node (lf 104576584825608357357895706) (lf 909832140035276850) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658034753) (lf 6567788569145960087572) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892968591) (lf 8855139796094808195088) (lf 13892968591) (lf 13892968591)) (node (lf 1098979476296319124) (lf 1135009369000837178) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15369543845) (lf 1098989367538212938) (lf 15369543845) (lf 15369543845)) (node (lf 3473719) (lf 6789167521225479897124) (lf 3473719) (lf 3473719))) (node (node (lf 101165137297544) (lf 1080949679992406044) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738221977629) (lf 860278797419986952) (lf 35738221977629) (lf 35738221977629)) (node (lf 7584211023) (lf 7305676339897124077576) (lf 7584211023) (lf 7584211023)) (node (lf 3178861) (lf 8707664934791293583398) (lf 3178861) (lf 3178861))) (node (node (lf 10773348927599102173218) (lf 864790088797028392) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 7181262859) (lf 882786897200971796) (lf 7181262859) (lf 7181262859)) (node (lf 7986896951) (lf 9002749775282748817420) (lf 7986896951) (lf 7986896951)) (node (lf 107212853395484) (lf 1062947375842820146) (lf 107212853395484) (lf 107212853395484)))) (node (node (node (lf 11208417415) (lf 107215269593152) (lf 9003056051943247773766) (lf 11208417415)) (node (lf 63225878470707) (lf 837768494790950964) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820701) (lf 1044940129259290680) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 7231952420594004721684) (lf 3244301) (lf 3244301))) (node (node (lf 5570207763) (lf 783705508053106704) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 105561170018368) (lf 101717107859607) (lf 101717107859607)) (node (lf 15503777959) (lf 1099005860212703327) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 9002839860469435924516) (lf 3547567) (lf 3547567))) (node (node (lf 33537051025429) (lf 810733702887145500) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564847) (lf 105012488011784) (lf 1564847) (lf 1564847)) (node (lf 13577380161132323242088) (lf 891787497708158984) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424633) (lf 882796792604295206) (lf 3424633) (lf 3424633))) (node (node (lf 819750800901554310) (lf 102260219002920) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315431437) (lf 860288694903832612) (lf 7315431437) (lf 7315431437)) (node (lf 8389615707) (lf 8560090967907697573900) (lf 8389615707) (lf 8389615707)) (node (lf 10939449384) (lf 9002893914660080746552) (lf 10939449384) (lf 10939449384))))) (node (node (node (node (lf 1335429) (lf 819754099167117364) (lf 1044942872669356092) (lf 1335429)) (node (lf 58827831894059) (lf 113257751363624) (lf 58827831894059) (lf 58827831894059)) (node (lf 63227757748243) (lf 860288695038050342) (lf 63227757748243) (lf 63227757748243)) (node (lf 114852675792889672658419804) (lf 8707745985290935238668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13624254603) (lf 13086933076) (lf 13624254603) (lf 13624254603)) (node (lf 33538661834789) (lf 1135006070466052148) (lf 33538661834789) (lf 33538661834789)) (node (lf 1892547) (lf 945863680263340100) (lf 1892547) (lf 1892547)) (node (lf 3490079) (lf 8707745989688981749780) (lf 3490079) (lf 3490079))) (node (node (lf 83418980840616371454885892) (lf 864770301345923088) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11511056563710617616424) (lf 131949449314376) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 7315742763) (lf 7231790284410349322248) (lf 7315742763) (lf 7315742763)) (node (lf 3490127) (lf 9002902910864219226148) (lf 3490127) (lf 3490127))) (node (node (lf 270351) (lf 85767544700956) (lf 270351) (lf 270351)) (node (lf 97926681115941660810297348) (lf 76972189777932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443662547) (lf 945830694713180168) (lf 16443662547) (lf 16443662547)) (node (lf 89619861667856) (lf 1062942977796046890) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 4630585349) (lf 100066497855542) (lf 1099008059235991612) (lf 4630585349)) (node (lf 15906201741) (lf 810743595270570030) (lf 15906201741) (lf 15906201741)) (node (lf 64327135158293) (lf 882798991828877354) (lf 64327135158293) (lf 64327135158293)) (node (lf 974959) (lf 9003074034455920082956) (lf 974959) (lf 974959))) (node (node (lf 1140973579) (lf 1135039058432458864) (lf 1140973579) (lf 1140973579)) (node (lf 101716973740197) (lf 1080963973643927606) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852564549) (lf 1062958376529264710) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 9003056024455457079316) (lf 3359023) (lf 3359023))) (node (node (lf 12282159251) (lf 1080943083460100112) (lf 12282159251) (lf 12282159251)) (node (lf 138001260044443) (lf 1135039055815180400) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389501035) (lf 8707601867903835865096) (lf 8389501035) (lf 8389501035)) (node (lf 3342685) (lf 7453250308979743342630) (lf 3342685) (lf 3342685))) (node (node (lf 303139) (lf 9298239962830412316700) (lf 303139) (lf 303139)) (node (lf 1035941177349128326) (lf 1098955282677751820) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104664576181) (lf 666609716838957068) (lf 139104664576181) (lf 139104664576181)) (node (lf 783715955829489692) (lf 7748515314347014651954) (lf 783715955829489692) (lf 783715955829489692)))) (node (node (node (lf 13221798021) (lf 1135014320964337722) (lf 8707908145663846449220) (lf 13221798021)) (node (lf 96218744414351) (lf 1135002771931168814) (lf 96218744414351) (lf 96218744414351)) (node (lf 137453652033738) (lf 1044940128856637490) (lf 137453652033738) (lf 137453652033738)) (node (lf 3195139) (lf 747678908178284564) (lf 3195139) (lf 3195139))) (node (node (lf 1224988445433233416) (lf 819734300642836496) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 31339772796967) (lf 9298239979323086733370) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047274535) (lf 1044950569250971730) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 7453286336677250744356) (lf 3391803) (lf 3391803))) (node (node (lf 6107389979) (lf 783712101901647900) (lf 6107389979) (lf 6107389979)) (node (lf 11658630518499585720348) (lf 801715506838388744) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16175194347) (lf 7231925392399170682888) (lf 16175194347) (lf 16175194347)) (node (lf 3441009) (lf 828753597075750950) (lf 3441009) (lf 3441009))) (node (node (lf 12148056197) (lf 98964099989544) (lf 12148056197) (lf 12148056197)) (node (lf 981897982089117834) (lf 945860935041040404) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781943) (lf 747674507984289804) (lf 16577781943) (lf 16577781943)) (node (lf 1080971123422527516) (lf 9003074055346641010738) (lf 1080971123422527516) (lf 1080971123422527516)))) (node (node (node (lf 1122313) (lf 5637734435) (lf 1062960569982353482) (lf 1122313)) (node (lf 92487031319405306755432466) (lf 864790090139303988) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778331) (lf 1098983324787834936) (lf 778331) (lf 778331)) (node (lf 3440913) (lf 828743701471100948) (lf 3440913) (lf 3440913))) (node (node (lf 5570453523) (lf 810727102596153360) (lf 5570453523) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 9298239982621621616704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66527500754985) (lf 6051162634893771505672) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293509) (lf 945846087204700196) (lf 3293509) (lf 3293509))) (node (node (lf 51129237020685) (lf 819740898920677404) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806208975238779568160) (lf 1062954524547579912) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1657395039200706664) (lf 1062924286098374664) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3539321) (lf 9002902911963730853926) (lf 3539321) (lf 3539321))) (node (node (lf 8486322024707295297670) (lf 1135009369000722472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 891817740586237988) (lf 1695823) (lf 1695823)) (node (lf 16980599019) (lf 7231952416195958210572) (lf 16980599019) (lf 16980599019)) (node (lf 138549404860456) (lf 9002902921859335503928) (lf 138549404860456) (lf 138549404860456))))) (node (node (node (node (lf 1335431) (lf 981883685752750132) (lf 1044943972181000252) (lf 1335431)) (node (lf 10994736881380117200906) (lf 131948912214056) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222074355730) (lf 945860936248999974) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 114852675792886373586534460) (lf 9002902897670079692812) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 13624369291) (lf 13087211604) (lf 13624369291) (lf 13624369291)) (node (lf 64324987412517) (lf 9298239976024551850036) (lf 64324987412517) (lf 64324987412517)) (node (lf 1925283) (lf 1044942872669577284) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 8707754996888236507156) (lf 3260709) (lf 3260709))) (node (node (lf 99516339626131) (lf 1080943082922901520) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526455) (lf 1135020364117213262) (lf 12953526455) (lf 12953526455)) (node (lf 16040960235) (lf 8559955857719852957704) (lf 16040960235) (lf 16040960235)) (node (lf 3293523) (lf 9002920925262728740900) (lf 3293523) (lf 3293523))) (node (node (lf 86441664369572614215221262) (lf 85769960620060) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 125357547602052) (lf 891789698409218060) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846315731) (lf 1062924286098636808) (lf 16846315731) (lf 16846315731)) (node (lf 837759150552727568) (lf 8707746001783609655338) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 2483200005) (lf 102265520717882) (lf 8560181070686570725444) (lf 2483200005)) (node (lf 15906152589) (lf 6863008546213539004462) (lf 15906152589) (lf 15906152589)) (node (lf 64327135043605) (lf 1044940128319766570) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056383) (lf 738671706776043540) (lf 2056383) (lf 2056383))) (node (node (lf 3154239499) (lf 6715317483540607893520) (lf 3154239499) (lf 3154239499)) (node (lf 134702322573477) (lf 864793387868880954) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443580645) (lf 945866978798223434) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 6789149506826970382372) (lf 3522863) (lf 3522863))) (node (node (lf 1237141) (lf 810733698323644444) (lf 1237141) (lf 1237141)) (node (lf 1126004372998013082) (lf 108864469721158) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16175177963) (lf 747672308961034248) (lf 16175177963) (lf 16175177963)) (node (lf 3195235) (lf 8707628905994274553894) (lf 3195235) (lf 3195235))) (node (node (lf 1351843) (lf 864786790262095912) (lf 1351843) (lf 1351843)) (node (lf 57729259986953) (lf 860280997248581652) (lf 57729259986953) (lf 57729259986953)) (node (lf 138554908754100) (lf 6125057699778824273932) (lf 138554908754100) (lf 138554908754100)) (node (lf 837759151358033948) (lf 9002893911361545863218) (lf 837759151358033948) (lf 837759151358033948)))) (node (node (node (lf 4764803079) (lf 105564055699520) (lf 9002920943954426413126) (lf 4764803079)) (node (lf 1974447) (lf 6863008549512073887796) (lf 1974447) (lf 1974447)) (node (lf 1126020317460381850) (lf 882810542673657912) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293443) (lf 7231889370199221420052) (lf 3293443) (lf 3293443))) (node (node (lf 1187983) (lf 79170474672144) (lf 1187983) (lf 1187983)) (node (lf 65424633258023) (lf 105558888218688) (lf 65424633258023) (lf 65424633258023)) (node (lf 16040927463) (lf 127556167467100) (lf 16040927463) (lf 16040927463)) (node (lf 3277117) (lf 9002812838871671652388) (lf 3277117) (lf 3277117))) (node (node (lf 14698127515) (lf 783712105122873372) (lf 14698127515) (lf 14698127515)) (node (lf 1564735) (lf 882810539452432392) (lf 1564735) (lf 1564735)) (node (lf 16040943823) (lf 9002812823478508863496) (lf 16040943823) (lf 16040943823)) (node (lf 3539313) (lf 882796790993616934) (lf 3539313) (lf 3539313))) (node (node (lf 30239724216359) (lf 100060390408232) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738821) (lf 1044940126843371540) (lf 6241738821) (lf 6241738821)) (node (lf 66528306077753) (lf 7748380185467472363532) (lf 66528306077753) (lf 66528306077753)) (node (lf 95668450738216) (lf 1062950674377441336) (lf 95668450738216) (lf 95668450738216)))) (node (node (node (lf 9740205152082650513412) (lf 131954482479176) (lf 1062964968028864594) (lf 9740205152082650513412)) (node (lf 133603213615283) (lf 9298023803242437673012) (lf 133603213615283) (lf 133603213615283)) (node (lf 942181) (lf 108858027065404) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 882786895388966932) (lf 3178773) (lf 3178773))) (node (node (lf 14161191059) (lf 9297969740255699828752) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 981897974504865864) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66527500509225) (lf 7231754255613330292744) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260743) (lf 1098968476816998436) (lf 3260743) (lf 3260743))) (node (node (lf 85837127663781805736280084) (lf 7084387479601361141788) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 860268902083624972) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175177961) (lf 882780299929878536) (lf 16175177961) (lf 16175177961)) (node (lf 3391869) (lf 9002956955159259398182) (lf 3391869) (lf 3391869))) (node (node (lf 31338833174537) (lf 1080969471201902632) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040714443) (lf 945846088077295652) (lf 16040714443) (lf 16040714443)) (node (lf 16846315707) (lf 8707691942095406694412) (lf 16846315707) (lf 16846315707)) (node (lf 864786796906020910) (lf 8560235107285029503032) (lf 864786796906020910) (lf 864786796906020910)))))))
set_option maxRecDepth 524288 in
private def p28625 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4421241ef838207ba1dcc38d07710bde1b682f685f70db417d428b838a0a2a142c1c505090a260e282888457070c11543b7871a0eda1d9c38d07650ed61c683b487b30e3c1ec43db871e0f6a214c391085142861c790a0a24f13348935141837e450287dc1c521f5464e02890b4a3230154858518f81da09d48958116a31b01ac88a41f389de07ca8c5c041072d462608b913b072d1ab63b886ac8e531cec39446cd8ee21b328c3c1ef03e2004424481daa30b1bdc3b24e5d81da3dfa6f2c1751bc9395672a8e5ca3071a143b2518182ce431a8bfc1c50bf617d414540cb8196031c016439787060e5a8bec497004244527b6c5f90c4d109e1c884269cab45f472a843f1ed945f621b84331ca545ee0d8834502a605fa8bcc437209545de21f84372099030e0b380c303591c960a9847922e61054395872d0f121e04344872502fe06542215175897a1432349c6ef0d2545ce0ab85f3082a11328b8c5fb0675455e8ab8f051c8210c4783439f80960e7a8b7c4e50a1945b61b6813505ed1dbe3b8876ea2d702bc0c851699aea341c0ba8d1ea2cb45948b4817902f633d28b4cd1d02ea34128b3c4e50a11459668a8cfd02ee35ca840ceb320aa10d484046238c76188a7bfc3830082045489d8396884f168c2134f758a8a189272ece5d1efe10d47ba502b9d1640ac21a901a884f0424213433d86d60cf28b1c1a1029d1ad637086b48743015c1d05161834206328afd15d00ce07d28aec4ed09d2191213ac1bd04e92b4e4d48ad3068a2bba8adc39101fe109a8acc5fb0679455e8ab8e45085a391a8abc43b086a3c828aac391084d454e26a805f0a0a01fc3a586698e7219a28a8c13505f942e60e084e503e11ade85c86b6a29f02ec12544db89b6163416f848703ce198c3a2433f86d60cfa8a6c36b0bf60cfa8a5c15d031d38be32385ab0c35159625685048ac315942b084a49c4b06ec043821e9c1f383c7128e1307c238ba712ce0f1c4a0f7c70b5149878212b41cb4e2587ca383e7128e2107d6383a8a3c3e707c6414a8a2c36b0b2a166419d51438376023410f46f78e721bda8a0c4cf00ae076a89fc0ef007e0ad421b90cd227b432408a46858e721a122bdc57b0c8944ee37c86878dc21a1a6cbcd971b4210cc6bf513987d60fb46845137a26e10f42188d9aa26f365c21b8da0a26b124c24a8604a267122c2468604955b13bc55651318c960dea848c0af015a4244035802ca24f06fc1649126a25f12c401a90daa25b12d428b81bb010e437410e86af0d3144ae33f86c18ef21b02894c1bf0586449e02981daa24b449410281ff1d8544967aa81fb1dc5448e89184b9096a416a891cf0b09623c32215c10908550b961b282e483e70704039825503e544861748aac850300b4855828105f5447e04b83d6a23b057c0ad83d6a2371e2435b468b8f021a2a880c5cd2201446685c8712a22f17dc2fa84a4a22b07040f95113812e0f62556c1c11559444629583d907aa00942fe84a487030da41c0510f897e1422886c19b01b1442e2fc8628a213055422751078aa215d2882c55103be092a881c09707b544061b281df0aa2092c0ce82e6a1ff17cc0ab832ea1fb155c322439d80aa0e7287dc5a302120a1a87cc5930b8143de150843f01da045a87ac4af03a543ce03e877b8d36199e3bd8666a1e3038c05950ef80be01fa876c1b70d321bc43a381d3072e16b428250eb8b061042874c7510d39439e02d807ea1cb082484950e38caa1bc2870c48f09120eda86fc60f087a16d286ec1b70076075286dc1b721b30ac40ea46f38de61d463b48750a1af0ac486ac6110b69197632e87630b69434e0738080a1a3006c00980808e171c2c3bc869883a300f40dd84bb03a1433e21b80ef022d433625c82b503a9432e08b90c98d3e1a0e3a98682a18f17e422d4601871e1802862c13d0359180629780a107b103ee300833a81f303ec07c81aca187159c2045091830e02b40d680f9038202cc01681872121429e0e282c1214d430678383e51e051aae09a831d029d198e33186aa8d531aa4380c7390e0142fe1f29050a17b18e42ba878721731e243aa46fb8ef21c2a32ac6550df5001e0038005053642e21cdc38b07351abe3bc86aea177131c1d0471d8cba1c72004c00900021d2626a83aa8cb319643a450b9864e162c13b46c58cba1b1237ec6590df942de32485748d4f1dec35350b5898242ce1c5839ca1630e2c26583a0a15f161428550ad81fa049a361d0ad1b8a13046e546a58ef21a92358c6c30ed21ac2856c4c3099e385233cc75b0cf142ae09c8137005904ce0998131005942a605d80da955b01cc0fa437d86c20df22e2c2b901fa0a1a2dfc5c5091a16fa4f3caad06220c0c18789e6955b42a45568305140142a6183831313b9429e07e8599050d42960d0818ea147428c7f483e31ff1428e1f383ed1fc942860ad815f07b5427e0e08021092e07da84ec1a3031d426e80382b11dd1426621c842d200138167028e09212f0fb48174e0587de0fac7025093836e07427d4cfa92126425c77f82911f653ea67d482a7051e0a8c76f5097852a0aac7695095871e0e2c80d902707be40c2849d0931f533ea414d82b11da13ea677782971f51424e7708fa5053e3f82848c06f0359423e8479091006200d46d45091a11e343401d8cf4a11f00cc01c803f19ed) (q (ReplayFast.packedGroup 6 0x442c31486770bee1c141ed83c307461022537c191031e03e48ca815f1536486490a8a8a8ebf14e42b8875d0ebe19ec37680dd2376028c5374a67a42228ec12d8a7d13ae0dbc54e896f11fa10440678a8b09fa01e406d86790cf61ba43ae837f0ae20c0418485330a72299c55081350c5206b431d85f50bf6056414491e2a433118454a52178cf2198290aca9b1532109454a8415072a412a909c72d0e29484654e855111fa02ec4eb915f1515483e3aa8572a2bf13f403c915ea41b05748a6520b89961702904c63b0c51481e1158240a40b192c1a391dca3fb15541fd83a51531474e1e491ab8aaa0fe22cec59d0c89468e28291498cb21a6a537d14b068e29ba4b7c8fd12de45242c1840b151e468c12f8a3aa34706bc05480bd01b219e437486730e2615541fc83c91536098c53e91cb22162a828a4c96f23562a7447e896f0152452455091fd04b629f40d789d7234619d4345920114de17ec54592050a6618a28d1c1af23a6468a902c1af09fa01e42b890fd234547f68a48aa1153a23f44b780a9035e28ec05d80d90cea1a2c8fe8a7d0ca248048808a6f0a66480e2fd8628a3fb28ec54e88fd12de0e040d780a901760364339911b06ce275c88291fca2932a7447e896f015206bc3248539220228ec12d8a7d06a645248e5510181761544880520182a60d140c051cb86a6472a8ffc0bb04b628ea8fec31f14cd47ee05d80d8a3f3192c1be861d23ef1d8c37251f58242046c01651af881a2a2c8d78a8ea3e701441cd51f1833647728f7c6a30df147b62f983c9089d47ae85582fca3d343f406c51e78c06117a2a1c543094947962e9812f0889478e09a82faa3c302ec8ee51df809a02ca8eec37d236e03628edc55123b545268ed86e50c6a45228edd1bd235a15ca8e0c5390c9211cc0aa85ef079218748e0844ea3b31cac34451d78c3a47563498784a2a706048a980d8a3a701e454551d182ae113a8e7c4e5222947362638398a397192c1be51c982be11728e3c07901b5471627783b8a38717bc22751c18dc21e0a2bbc1690c0611722b8c5770c6215c28dfc395152946f60d891bb8ca20df28dcc61d0c6a15ca8dbc67b0dd546d602481daa3671d642ba51b18bf211728d7c54f074a0fea8d6c6ed0ebd46ae2378a94a353050c0d651a780ca02028d2c1550bde105422651a3815203728d0c40f081a2a7454784fd0a9e15d28cfc555049545ce2e9812f077a11128afc0db21fa15d28a9c6790d1d454638e86f4a29f17bc22651498ec618728a3c01522a91ad635a8694a27f130c0ed406580c601940d651318cbe19b2888c4bd0a1144368868180a213067c3a1510181b215cc87ec67d0ebd43de2f78770a1eb04242d18288a1db004400e8126a123013484850df896e43b2392c4650e490a061b68280a1b70db48a844db8372136a86bc3bf22a543360e0915ea1530c3488047918962437a3c7c4b921ad1e3623b91728f170fa48a34789806e45223c3c5f721f91e061b3914e8eff0d848984779836e44fa3b8c47722111d261c287488ed300fc866475b8972436a39dc1b721e91ce61c791108e63010487b4271837a09c20e6c1b703990dfe1b0837e843706ec10d421f8376087a10ec1bb04390f4e1c383d28ddf06cc85443a7870a0e9a1d6c38507590b9e1b282e683cf06e40f341e583720792125c36704950b8e1b282e285c30d94170424986ce09220e9c1b703a5073e0db81ce843306ec10c41d5836e075213bc1bd04ed09ce0de827286f70d841bd437986c20de21bbc36106ed0ea61c283a887570e141d543af870a0eba20cc3890831107e1c4841e88370e2420d444f88ee113a1fcc47b07f11bb637786ec8da31bbc36846bf8dde1afa33ec6ef0cf9067e39d819e8d231cec34847178e761c5a370c73b0e6119ee39d867a801f1b8400746a38dc21a8a335c6e10cd5197e39c865e8ce31ce4338471f8e721c7a047c75b011d1d663ad87588e0f1d6c38346bb8eb61aea391c7710e451c9e3b887268e0b1dc438247638f021dfa396c7810e591c463c087108daf1e0436b473f8f121cfa395c7890e551c4e3c487128dab1e2436a46c98f121b223a9c7530ec51b7e3a986de8da71d4c36946dd8ed21b72337c7690cdd1a5e3bc86968ca71de432947198ef21c6231cc7910c711d163c586388e871e3c31c47418f1a18e239fc7870c71121e3a084868e7b1cfc24346978e7a121a34ac745090d19b63a18486833f1a5c0cf46618d2a067a047c66d011d003e330800e8cbf197c007465b8cb6003a32bc657001d194e329800ea1b306dc25890d8865f0d8c197433186c60cc2228c47708a1113623b844c888711e4221444788f2111a222c47908890fee23d83fa883b0e2420e50bb871642ea8b8c36b22e10e7e1c5839e87430e2c1d0515986d645628cec321070144862779120a28714748a1511d871e447288fc38f223d10ae2d1842aa2070e3c881519b896a43728ccc06921c143fe1b190fea2270e3c889439d87160e728cbc051216503ee1b580faa32b01541cd425986de09620edc1bf03b50e661c5839887bb0e3c1ee43d7871e0f5a1eac38f07a917160e285c485f30db417c42fd86da0bf217fc36d05fd108e1c8842286830dac1a0433b86d60cea19cc36b067107d60e081f483e307040f841f7838207da141c1c505050a1e0e28286884b) (ReplayFast.packedGroup 6 0x4aae60f92ab191a2fdc65b90e78782010c60f836f06d2424c350869b0cd219641f78b9d21ce15ac0728266a1cf0db41b7850309a6439c0fb52aba53e4aa65f992a798120fac600529d806e4a72952c29718f14a8e01a91eea5434a5c3c4529f806a424c94ec3bf00be1dea94dc36b06de4a6629780a104554a5e37c866b00fd4a463bd9092984325cc1b6836f184212240f8528d89aa0e1432a86970e92147428b83f707b233228d1c49307b130866108972a1931c7437f50b9895e468c39d477b8ef601fa857c77b212530b623d80c1033d30968aa8c5098430db41b790b3002207ba60fc36d06de13bc03981f698370db41b790b897d300fc15490c89777148c881497392e62eec5f491951835304e00d80b297d330841f583ed251929f653e817e970f12fc8574b4f87fa18021d3c4d5074d25ce9488973185a10fc21b8c1b183e2d3c246914707352d3e9488973185a10fc1cc8c1a92e74a44609897317d200fc5a7828d184210ec60d84cb184a1a84342810f02ee465c5c3529580d20ee2948cc13184a2d3c146897317d200fc89e4c29868a0d4c56a4c2592e62fa401f9291095e12d46128c2925271604287529192e62fa45a7828d03a94a3e89e81d4a51b2e1c11e8c28a517165c2dd4c1381de03b460f928718254a262608398a50f0dac1b685a38212168c14552858a46152260cc7510a75305e0018005043e1ac413b4c1186de0da4936497384724a145dd8b87169e18fc1b581a5047608b46148c19031230440ba928712e6305c16282b7185a18946098611064e2622943cc1918522d3c31f836b06d225fc1938c13057e30b43128611132525ce60c8b4f0c7e0dac4b9830912860c9c1a38c13250e254a4b9cc19169e18fc1b5836d12e60c9c1a38c1312fa4a1e15f8624a50b2d3c31f836b06da0da416482c3057a30b460b8c13183208ec1168c290c4a30443088327154e27dc1848ac6a50716641424a71868a29c2940c32724ff145c712466f8cde1a7293ec96712ca0d1c4b850c9822a432439d5273877e135402f83aca4d300fc933c1152192074a931c3bb09aa1592930c4e307712d3e1b5836d24c22fa45a78c13050a43ec90a8599183e2eec3bc8c2c969f49845f4926706da498c616829f1396499460b8205040e2d3c612814924de29945dd843f183549961b683690645498e9308be924d249845f4926706da272c93184bf184a081c1048c17029a2d3a931d26718320db41b48a6106d6297c0d28327068a30444b18231045e06246148b87073a0fbc60d5261a4ce0dac1b6926b182649849328a5f045a30641938c10a4c349ac60991411836499c6169263177649cc020843f24c2162c93dc2750d8e49e63428114a4d70dac1b682850506123400a81daa4c349841508c12a4c730b41b5836d06d248549358c13052a498a93bc4cb073d49d62c585b2a4e70dac1b680e901da0a0c609527189820e72533c0d314cd49be260839ea4db16141335267a4ce0db41b480b50646305c185830d139d49ae616836d06d2014c0ed84c3184a02d419185df182d49a69308c1306da0da41489262a4cf4984609926717d20a5c60c5267a4c2304c9328c2d05420a545dd814b182d49969308c1306da0da48938bbb0526498e1918c16a4c30dac1b68285050648542468599002a2eec0ed8c2d056a2fa292fc36d06de019c0f7525d8aa215ca92dc3510efd49661b185f10e7d495e92b8a73068e29aa92bc34b06a22afa92ac65123bb06cc8ee51efa3de424a929c39110ba21944348861082a0f2423090728b3b16842ce52518be21872927c03f0399493605481af0301492e26591968bc3172c2f052498ca619fc08a51ab818246aa923c035040a12e4155924580fe490e3bd81d2a48305a4301845aa47f46dc1bf523d82a617c4197523b8bae0bfa91cc5d3025e0b9a91bc6cd0db148d63518694a3af0d348eb52338a9e15ca918c6350ad948be2e682e6a45b13e4518522b8b961792914ce0f0f1641141f790768207041c08181aca44f0dac0ae81aca44b057419f5211825e4842911c28d242a3ea2910c6d70dc9487e1818904a41f16642e046ef835e192405486ee8a231cfc907450f8a1e1224288510d835e19ec348910ca42f485c06c521d898a16f290dc05d03cd0cc60cc8330a43317bc30e4137826e0bda87fc26b21fd485607e828288b30e441c78458a423174c17251ff8b5e043475951fda3aa06028ebc1530be2475c0c051bf8c7e18a28d7c04700ca00b28d0c04b07352a860af818e953b122c24d85c0953712fc2e04a9983b6090254ac31f07012a3e1be8a8b830229f634886ea94df02f406c4a678ad6099a51dd1ef072d1bbe29c9100816b02d413286ee93af130c28646ef953a1bbc53e8651016a10345478a8b04ba28ec4eb80c123421d7438b91af153125be110914c91fb05640ad802c8ddf098405ac8fd016a102c5458a8f017a098c12f8a7d13ae28ec03c86ef0ce61c4c8fe40b592de23f454e80b5032e06cc53e838113ae052c5458a95032201e427e839501460f1406b867d0e1102d654e88fd016a194453e91ff153a23f44eb8a8b09fa01e406d86770e0a46fc1e2475f8b2e456a1e1c4fd00f215c487e80dc816b2a744b788fd242228ec1b7825b13ae29f453380b5017a2a3c2b38a8b09fa01e43af8aa114de028c056823d01ba))) (q (q (ReplayFast.packedGroup 6 0x497c95492af0036124c5aa822b0b162d4c5ae86990caa1a5c28e92b096bb1d6c5ae4caf984225cc92389731842498c65781d2a4c725cc60f8c21191a135434d865924c64b1c28152638d3619644b98c1f1842323426a9263258e1412931c6a10cd225cc60f8c8d09f2497c5af803521dd2d9e4b98c21183e4b145b3524784124aea5b3c973184200240fb866d14ce2d9c103820924be4aa45ac8b7b16be2d541638b4701da2dbc21d8f7e96cf25cc610800916ce498c5af8035248d498e92f8972a48f25cc61080090cda299c0e786a10cd2307c8778c8ca29313142dd849b0a9132be01a92ba96cf25cc610800903ee19b45338c1f0086074c350869f0dee1b7c1cb8b6719762e7461c92ad17a20b046268c7d195e0c9c237846d06b52d9e4b98c210cda299c004804303a61a8433490ef24be2d9a5f8c36b06da2fb607e828a96cf2dbc1f6823d16851d2e92e86b70f01002660f8bf3180a2fdc1dd80090e06195433586f122922ee460f8bf70776497c5a5803721de082c0a58bee801319b45f98a67180a307c5fb83bb00122ee4600843b06da0dbc0f8849516cd002633681f717e6299c60280091802307c5fb83bb248e1d2c6068439072e1bd43a9926317de0ae45f68bf10b16184c2da526386da0da42ef926315de427e1848ab88e97491c60f8bf707760b1c84f8bef0df219ac92f8b4b007b082c8774009983e2fdc60283bb0e8e1d2c32a86f722922ee4600909f181a10e41cb803d00120f7c5c183f717f64a762919112a13f307c5fb836d06de427c0e084c5248e0e5c21683df07da2ff45fd8b830b2e03fc2918097009a1294016805b2579491e01b92aaa29301041cb843b18012d9e1b5836d1efe03a4076828b17d907de3368a6716ce2fcc8a48a67098a307c5fb8bf3180a0eec9658bed06d60db41b785c1092a126c0fb8bf1003632a41158beaa293307c5fb8c0507764b2c5f68c0d016a177c5f7814b1cba2ee25b3c66d14ce307c5b391491966323465d8c1f2596313405a85df18c6497c0a58b6317a20f0472e514986da0dbc1b49149253a33b40f7925f0646016c5b98c6f077a491a72ec43f1cb94a76932929ca547010c95181d2a54b10fc952529d8776010c05a925f251e017c95f528f96f6177c5ac4c518bbe02d25b3c66d14ce307c947929d007e19b45338c1f07062d9c6598c510412074c35086f70f124ab621d8cae98a3307c9564b6796ce0eec1de92b696cf1694628836d06d24acc95b8b67040e497c1918b58a56703b49648f7f0876337a922c03f040a491294ec5a50cda299c94e8c5125664ae41de92c9259a08c461f52cd9952321a964c3bd00be010c95fc20924894ae62d28c5114ce307c65983c1173a30e460f8c7d19530dac1938a6a973b08dc94d8b9d07c632a2959cc1f256e4acc95652b7a4be2dca959d29d16ce081c92f8b59254b052c5a34b6787764abc0218383098a06dc31f81a506da0dbc0e986990caa170424a85870936165c0fb869708b6016c00d806707560f6c1e58b66a53b307c947cc8d2293327495d8209006a0efc02f9244a1cf126c2de4a67851a4b2c5338bf3254a3122533ca67051a4b2c5f690e717de052c5dc829917e1439e1478bf094cf0a345338c51052e0a741488c5d02962f22628d2cb183e316c9648c5718a2082492f8b5498a3010c84983bb098a1a8437b83970b82165c628842d18a5299e14692cb053e0aac9328c448cdb4a3c336828d2596299c8738c05053e315a873c28d25960db41b490e717da0a541918beea1cf0a349658c1f06da0dbc14f929d1899299e5f9829f189119b660f836f06d219b46468c9d17e6135492f8b5f00be0efc104803503a61a8434d86690cb201f45338502a1bf4524280466da51e307c966858b257e19b45fb8cb721be082487350df983e32dc1f092b3256e145c94d8c388cdb4afc3368c0921be4ae2951c69b0cb2498a86fc0430776082495183970872338a336d2bf077613542c581bd07060dac1b6836f21be497c5a5805f03de07c400d849304562fac28b83e10cda2fec95ac701256a0f6286fc58b06d60db41b790df041207bc0f8925f2566006c249851704562d4a966d2cd2552315a968c5370d2d4b3695492cca59f28ec0e952a986d60db41b792d103dd437e02181b7077613541c181d321be1a8434d86f70cb20e5c93185030b4e14d434b528f86d60db41b792a9251e4b3496792d1803a0a2c24a81f0a59f0db41b781eea59b307c1b6836f189231345f6929d83de010c0338b5504124a7484952cb86d60db41b782850506125400e81f6a5070dac1b68ca525063122964c36b06da31349418cbaa58b4b1464692c7877e4aea962cc1f07760f04956528f86d60db464e8c0519da315c02192870b320a1414582c119aa0a340748bdf086a4a3a954d2a9193a4afe6028ce924be2dcc95f92c387de2eb295fd2bf07c23312960c09504554afe60f8cb3077a017c0218c1f19660db41b781f1257a1c0c35181d5052e321a95ec49309a6444c95ac3f707554aa695492b52577497c5af52b5a56a4ae692f8b76a56f497c5b352b5a4be0fac5b752b387c20e0c95781bd0e7a1bf4958cc1f06da0dbc0f781f124be016c00d849316c62d9c1ec83bb07ee1d22957cc1f06da0dbc26984d503ee019c5b152ada4be2d8a955d25f16954aa695582092551) (ReplayFast.packedGroup 6 0x7e40fd8b588a030db41b5921517e212342c38495214e4a1c286828d06d633546768c87086616d4280834713dd14061b489fa84db4a1c004836b06da07f4280804304da429c5f892150b0e0a3415c873b0d3e1d4c0a48b4300ba0f043bd4b4396d62dec94784330b65169e2ef85b284db1404943826d17ae2dfc2d3842d17b5169e0218383001207f42d38b4700ba0f0495045a786d60db402285a717ce1664145801d1835169e9438bd70b122d0c0a685a69687010c00481fd0e761a7c3a985b30bbe05345e2426d8a02010c1c1800903fa4a1c1b5836d16861cec350869f0d0a1bdc3a9826d087e1e245a98b6b029a045463480e90bbe0a2c2c385b296a703bc08a426d808600240fe873b0d421a14943826d12e72e940778435022909b6021800903fa1cec35086f70d0a09b41178383250e0dac1b68c3b188603bc21a8599022e1e24145816d16a6005401190f084db010c00481fd0e761a84342928712e609b45e8843b19a1306e071808097a303a408b816d173925ce35086850012135c1b5836d01de10d408b816d12e60a2c5cec01500462d9e07280b292e7161c2cc897296871404021800909ae07f4943836b06da0dbc14682b505060a1407480230b0e126c2cc822b176a310c66e8435212625ce1c1800903721a6438c8697083a145c28e844919e22eec666450184d20dac1b68501051a485494182b5179914069438c9507122e6400484d703fa09a40dc836b06da0dbc2808283242a0a1494180e900462f342c3849b007e10dc115873b186a1a6438c8697083a145c28e844919422eec6484501801207f40e78b9906de0da4350869f0d361a143a9865916862d7c11e85010ad60384133450199424a1c64a800909ae07f41b5836d0a0225cc65282c10b322f34145803f004603bc02280e1021e2d8e0b680b296872e645a1823d19412d761b5836f0a4a4b025a1c00903fa135c03b869b0cb21a7c3a98b99168614045aac56b01ca299a5a1c1a912e6329416082bb029d25ce9438c950bbe162462f82b918f225cc5e64a6786de0da41334973886e1e3a39ec3bf21dd19b61938c168ccb2e2c94d8ba08bbb135428145db8b2e45522d3c2ab056a2f122b2c327186900264b98c1b0011105e24d822a875b03bc136c36b06da4a1c145859919b908d60438089186a4a6c64840318556074a004cc2112e6002401885a7046a497c60f81c106da0dbc0f8918725521224146826d16be2d645aa85db225219b45a38e5d16f509b61b5836f06da07c424981ef003608ac0e09187051a134c244805b255200c42d38235183e09b46468c5f189230d41c283bf225219b40de8bcd194a31e4076858b064e105c13b8c91256a1b1a136c0310b4e08d413681bd183e497c2ed838306d60dbc1b681f1092607bc00d822b09a6016c0d483ad18c630c40a7912718ee31742c58327082e319c1ec83f70e921bf439e8517047631ca1d6cc1f24be176c0e0836f06da461c14681f1091207bc00e801b00b644a433683ad17a2397465d43ad837a0e0c1b5849306de08ac26983ad177e2f245f383270b16105c5ea83d907ee2f6c3a484390c26197437f44178a3a1ad48a143ad892a03b47bf8435087e455466e426d806e307c92f85a70bb60e0c1b5836f06da07c424981ef003608ac26984950912007402d92a9006208d46268c45185e44a433681bb1782316c21f83970de219541d583ad07ee0f64627851d011a1a5c3298417184900c62d3823524be307c0e0836d06de00c40f781f1230e4aa402d801b0926134c1368c4d16aa00dc10590d7060206a42ef85dd18b509b61b5836f0456176c18081a906d206f4533803704162d0c136807f0cca19ac3a685650bbe0c2c0a789eb224e09bc5da8cbb188608fc9464b4386da277a136c20b006e06f41c1830103520dac1b4807f0cca19ac3a685650616053c09189eb128a09b40538652967f082c01b929694cf08e45a1823b07de2dda018c5a724be2d7c1058c1f191a0efc02f84d5046a07041b5836d06de07bc0f891872552006c2498c49045606f461a8a670a0a435c3a3803300622f345cc9127047e32942c5928c94cf0c040d485df0bba32922edc3bb07822d8a2d3c5a7047633a22d3cc9d07d6337a11ac5db193a12dc2598ced19d219b42d38235187d19b60e0836d06de0b148c345a78bb6327425b8ced183e32cc92f8b73077a31bc33692cb18ae169c643466d83521776164814e8bb7497c0e081a906da0dbc25684ab194a461c89382c5029d169e1478ca88013308400481f783ee12bc2568bf283ef327425d8c04801330844b9866d14ce00240fb925f183e32cc64e8b73077a017c021836d06de07bc0f892a90036124c2698c5706d60dbc1158c3f03aa321c34c83270d5e19548a183ab198a0fdc1ec454d892615220fbc973184200240db81f70cda299c5b38caf0706010c5ae81d30d321a8434d86c10cd21bdc32c924707821e2421f84331956498c2b285030bb617742d386970a9a43bc1808973183e0d7c59f8b9d17a230e415c851b189a31f431c83270da209dc13980f105cd498e1b6836f09a607c2655c0430b4a307c93184d519564a1c1665263878215942ef90ef18c5491e3368a6700122d7492f804303a61a8437b85a5183e2d8c1dd92a3072e4a949474b5d80860e0c0db836b06da0dbc10481ef03e2)) (q (ReplayFast.packedGroup 6 0x144a3a8c273182e1b1434f81cc8def00fc19380ed043e1acc35786c50d3209dc23f81d48cc30b049074525971a149414b8b948a4b2e540a580430976075434c86af0d8219845c586650d4a00245c882d703f2149413a85870b22456c5d245258386002400580f703ce2e9426984d70722165c5d684bf094a0f842928bb08cc30024193851305ae052c5c8451384e609c4242800d043d0f3e327837b14be179216ec6c10d31086e0d88a8e817f03dc2c8841c81172d8c136808b188e31e45e4804309760a7407681d50d421a1408a8bc90876320a045cb6304da022c5cc8b8d16fe010c25d829703aa1a8434280ed017e045c21d8ba882df0f845d840bf82f22ea2047c0ed021d022e5b1826d011e022c1368c49052e00241b5836d06de08bc5198c3481172f3401f8c49052e2cf411e8ca1096a075434c86a10d3e1a7435786c10d0a1d4405f86df01da00241938517011609c410d81df079d02fe1178c34811703b4004835f064e145c10d821f04ee0d641ad82710a76091c122808b0b1a163c328817105ba4422047c0430976303414682cb05a2075434c86a10d3a1bdc3a8808f178202fc612839702de08f462c416f8706145c1f08c4f012e05bc28985bb0c0e2d5429d4513891612fc1ec8c5707fa0eec626416f801206e42c3849b0d2e0f6426e83fd189902fe617929b16ba307a047c04309760a340ea869d0ea21a7c36f86990d821abc351808f017e05bc1178bbe82df0c9c0b7821b04321214137c00d04ed05be1938383047a2f8c28b816f043e0034138416f8012078c16f82dd048a091c1938b3903720d7c28b821f0d2a022c2c7816f0a760d641ad8651036244220b7c61517b502fe02184bb051a075434f86df0d421a1434c86c10d5e00241b580ed087602fc193827104ee12142c3821b043e077c122808b02de09bc4fb83cf851a0dac1b48b6b021d09be29991be82df09bc0b785ba84df1314671416f86020a34303835b02e22d045fd40bf845e10ec61e408f851a12ec0218bd518220754076828d070600240dc835f06da0dbc1b486990d421a1408b817102de2a941a28aab14920b7413781e303c21a5c3298513079e02fc3bd808f16761982552c00906d60db41b78aa4982300241b5836d06de30425eac00906d60db41b78bd5177e30461938aa5954a290c0ef89ee981b0dac6068c3117820a5c5368327182130c625d804306d60da41578a6d14ee0d140ea86a10d0a0462606cc0d1782309621d8c52983f31641f08c4e981b30346088435087e10ec60f4c218d421a140874c1f984a30841f08c1e984b2d7461e4c1f99e233646208597183e1dea610cc3d25361dec54e8ccc983f122c2e04c11977e2f5694d8b5d17aa0f845f14c0d852e00241b5836d06de28ca52fc6ed0eed28ce19389cd9466297c0ef89cc97fb193c2f287770dda0dfa5fdc00906be0b740ef819f0dd60dac1b489eb13ea2fde327837e97d7122c24d85ba97730c0416643ad817606cc902426d84da0eb45b1cbf3170608f49534501869a2b02240c6530cfd0eb6935850116c625cc1d6928709022ee411c8b7e97730a345dc823901de10fc0208b9517a249e43b24bb984722e92280c50116f70dac1b68599057e0a125b1c23b04722ec25a3c2b724d525ce1b5836d057a48521d6c26d075a12dc5f9848184722e621d6c26d250e0dac1b683ad12e616641458285057e0b040748bfd09022ee24b9cc0d0a0308e45da4481886a010425684b308fe120400481b906d60db42cc828b050a007414682bf180a2e0c6048b5d17d6045433f8719083a11245dd8bfb011a194c030926117ed0eb61348bf325060afc652426da50e09a4004826d097612e464a9283194a0a3415d82c118be2f340fc803f075a493c3508685022a10c464c426d96c61404136897300864a1c00481b9168e304466a8c1f250e335421a80ef008600246768bd718de2dec0fc926697cf1254246850c97bf005401180b296f70dac1b6828d05520a142cc8c7696d70d4c4f54b4798222f7a4b9c50112e603945bf497380122d1c0fc80d316c6010c94382a903a61a84342866917ce25cc5bd8c21086a03845b54c21875a002402181f90552499a1d6c0e907592dee943843f01c22d4c5b549738012010c0fc82a903a61a84342928712e52d1e5b180430a024a1c5a380e5174a2dfc5c88b7b17ae2ed25bdc2b5184a074a5a3c00903f62dec5bf80e1168d2dee0048043250e06e45bd8ba517222f5c5da8c1f856a30943b44bd786d60db460f4b7b801207ec5bd82b517ad2dee0708b7a983f166415d828496f70db41b48b5916f60aec1914bd7801207ec021928703aa03846128b6a96c71404943826900122e6464a8bcd007e2f5c5b18c21184a074c0fd8c1e984b10dc077913c9843034c1348bd7007e00249418ca50576317c0fc81d30d4219a45f38c1f81c22d7a5f3c05d00f52f5e14682b525052d8e11e8ca118f200fc9438c9506d60db40ea86a10d3e1a143a98bd1194a1664145801500462d8c077810e97a310dc2c490d48a0309b4943800906d60db48538bf1242a161c14682b90a022e6464a8c5f03f2073c34f875318f2329411e8ca10f1e10bc64c4bc5868e16c25a1c2650a1514061b6836b242a0a3402185010ece1a8c0ea4501829214023bdc36b06de4b02280c36d06d6485415c85010012) (ReplayFast.packedGroup 6 0x31760e0838d09de445a62dcc5b07d60f848114c5ba02a0f94808455f8abe129262bc1b12401314e2c58274989f0eec8c54c4d85760a1a623c03f2196074a622c2a903a530fe2668c3e983701140338c1a9887133416285c08e031c043504c3f858a076a61ec2e906452fa610484af05522fa40059244987730840ea4c39808a306a267c01d0d4d0e8626783a0986308240e94c2f840e074a612c043259d307e1748284898f131c8cb4c178b5a2caa608c0a304810e7e267839e981b1b041394bfb89ae017410181e497b712bc8724bd5895e424a59fc3c1167d2f4610490ee979303f41444bc1895e43725dfc59901fa0b04144475189761d423a0c76f0e81197632e86f4974b131c1ce4b7f893610a25b5c48b03b52d762cc828896ab04545a9d1830b692d06328854f03662cee547837e967319441bc4a8fa3661ba243bd1f70c3510ae1c8842a8e9b13248da4749856a074a38fc52307a91b5e03483b48d8711cc05481af0c920d4c8f88a8e867f180c0b4833e8d0301cc8e24669a25609da333c40b07b1198e36b832e8caf09dc358927e8b6716cc14f82a11a1916ce68882b51a4d14d638f86c68a5f0acc0ba90ce89ef17e422b43cd8a460f621e5c52f07b501f61cc805780a2012c02b8055005e004c1c984130996131c260800f00fa44dc07ac013005e01f421884371c62004c017807d086210dc7948013005e01f407a84370862422a07ac013005e01f421b83cb094e0f34104802f21261a8434280ef07d200bc81382af01e90f36104802f094e424c34c8655086e10c4245801307b20fdc1d58a3320d50f2e8468f2d1c6a2d548cd86a10d0a03bc017903501eb05d4087407d80fa3adc2178eae810b0e2407a80850ca501f603e8d23085e3472053c145035901f624584a700fa029c1e58e4d1d4e08241ec909307ee1a6432a83ab07fa3a821e5c48b094e10bc72383cb085e3a8a1e5c3d90412424c34c865507ee0eac21783fd1d35029e1f48eb9085e3ac203ecdbd085e36da007c02f002600441e6800f00fa029c6dd8da91b7a16241e5869f0ea61e3c6d843cba1b236c2053c48b094e12241c480a71d72392c2c481b704120ee474f83cb0d32424a1e5c4d50caa1a5c1d583cb07ee0f6475240a78916129c24480a707e2391a053c20921261a6432a80a707d23a9c1ec83fd07ee0eac75040a7814e0fa42c4820921261a7c3a9878f1d05029e2c4820921261a6438c865507b60f6422483f7083a002c1dc86c307e23a6a03ecd211a1a348c67a858900fa466c34f87530f1e345203ec2b11a29003e253802f002a004c008800f00fa1de469b8cf70e7a34aa03ec0ef094e01f429a86570b1203bc24584a709120e2433185b3037a0a8427b8685219e05dc59c805f014e197a2d9c48b0b661c6c37e83e91dae0f641fe83f71daa0eae26a83bf00be0eaa2d9c41d08920f6c1f48ed689ef1d943318589071216d42d98b530cfe1c6433384f709fe21dc96846638b1203bc76e82a10cc619a43b286808cd303bc93c466384063b2c0fa82d524f514d625384890cd214d410582030cc63bb43538eca8cc7080c105858901de122c25384890e7a1d243318ec105d20ee47724749891207d4760473d85662f440ba87650d0a433a331c3bf00be0fa433183db07b211241fb841d21921d22331cee705d23b1229ac489094e19a42c480ef091a122c1c4873d051a0acc15682870cc61c0c390874d083a11241dc83db1de613541df805f0756140c43b83c90d2a14d478e466385aa198c0888ec105d23b8259cc3b91e211cf624484a70cd21cf43b28685219e05d450383b9077e3bca39ec489094e19a4077848b0d032d04333c58901de107422483b907b60454340866716721cf478a4b398f222ce41df8f10967343bc1f48f0e8cd303bc32bc2b50cd101f6077807d0cae19a610492668caf01f46e686570cd11a9e17481f48cd31d9c5e88dc28caf01f40778b3a8223135c90d407d856a0acc6e1400f894e00bc0078d0b01de373c1049267055e382a007c0ef094e00bc0078f2f1b4e082403e82af206d0296353865680fb499c797400f805e003c69c807d01de34e48cd86a10d0a045c0ba8d7880fb0abc6bc400f81de123424584a7091200bc009838900fa0fa478f83d914660fdc78b84d5077e017c1d588770e061a1c00780a7022101f6077802f002a00440db820921262fa434c86a10cd244f4146829d055e01f402e805f07723fdc7e28f7705d20a1a03ec02f00220e24329807d077e0ee4810407d814a01f2361c3bf0e910f362538b39079a42347968e350d862d5615790348d8703bc017919b0d421a1408b817520690f36077848b091200bc0098011079a3cac6d18e33056a2d042c480ef005e004c008841d08920ee41ed906d20f6017c0448b5c879b1624077848b09122d543618d0716d62d745bf841d08920f6c1e68e2296ff0ad45a04b6b80be0ee470e4b5d856a06dc077838924912d563bc8b5505663bea5aac7790b1203bc1f48f1b07b6112420e8b418e422cee343811496733ad475b8e491b722ce41588e86967316248cd869f0ea616d43078eae954b18ec2dc86249467122c24483fd076e1dee00d83d88ea3010c0ea46dd83aa0d6c36e869c844f00ec01a8cfe82cb089c0b2833885bb03dc14b827705ba0752289c75108fe073c34c86af0d82)))) (q (q (q (ReplayFast.packedGroup 6 0x46b42b751bba5de46ea683cd010776341a837c3c1077a41ba978c4ff09fa2ca2977d1ad25794bb68c083cca5d710e42168d9a9a8b351469981fd1b394ba66e581fb1bc533e667c81fd1a0d4b9e6e582031b7d4b9679282031d8d4b8e099814e94771d4425d804314754b8625b8f2c9eff3b2c1018f2a9d9303bc21a8f7e9a8f12bc8464d259d9234f469a8d25040234a269ecd3d040e07e46a34d3d9a7a35a2764d2e1041607fc1028ec8a5c33d6475f82031dd53d6610481fb1eb14b7e25984ad1e554b7625784b50976415a96dc4e9222934f60fe8d3c9a374b6c68b8d1b0866348a96dd2db087e10d46cd52db9b0a10dc6be52d9886a3c8a69fd2d91aea34ac0fe8d3ea5b34b6477d82031d814b660fd82091ecd4b5e7828e41086e3c328acc16922b14b564f98345129d319e02e8c66a59b0d149664f179e2e28b2969c1df1ee14b4601f8d16a59f12cc8914a8f8ca22a3c8de52cd82a6086a965c1b125594b2632192c782061092962c4f90ae93aa675484331d254afe328837ea57b19442b94e1d877a38722b7c6510add2b668d691ba930f2b641a38353130d2b664dc834515b14aee3658918a4cf149c1ff83d48cc7198c17245298c8614a41159267013206b2707c2e503320cba3c5ce0f24521e2c1f883ed2091230648c835511e9018603081e68d972304461834d120d198e33186caa57314e492852b786920d2c4c952b58d761b3a959c04501652c9e239846908de2c9a460c34706a6230292dc5ab0c8e06cc188925b2457297c91552b18a3e15227d2ce6d1f4a0a74770521f8a8e129278ed21f1e3a245a90fd21f06220c2c479521fa43e02d2957c123029d4ab62e6830b219143ce03090f2a5574aac1a8835311794aae469834f11fd4a9e00b80250165304e0088c128b670d4c2d952a587761772951c3df07da388a950c349157d4a6e2db827b05994a5e31e8628a4cf0274933528f8c9e0dea946c34713012c4691c8b10a4ff14e4845527b87c63a5a93cc599050d432632790c8818b031403a526b86aa2be2933c5290455498e27383b29587031409c8074931f2bdc4c7834d158526261a1834f06a2262292fc64f0ca22c5a927c34f06a226e2900c1b1069e2a2c90052498a4e0f62835d05521120eec8355247a0ce0ef48285245812602440d644458022004c06843fb8b960e941fd8444a48709ac90851ff826647fc016523d84f245640d082faa43704a417f52198722490445a52139e1e179a2b6c7550ad9483e0ef9238a40b007c1db520183620d3c1bd51ff823a053a317c31d0c5d47f60d883530efe297c8f651fb815244f28fbc495093615a2396c47b1a3a17cc396518788e2461a8f8c1c1038a0be23a2c77d0c351cb639687448abf158c2af51ed8c8e16a42f24f1389f20e5474a462f84f6478a2f5cf13077a3c222f3c5eb0c5e179a8f0c5cb0bd1476e1a385f123ab16a430d51d381a206b28e5c5ad0b56288a8e2cb1b161e16b454651b39a3a46969098d20a33717bc0aa91878c3647540bf4e439c8629548c1c5af0169432e2d585a913a5390e2d585a9147118ce3b787630b5618ca641c023003a03420c2cc7d19060efc0c24c7d98fa390c8c18f2c830b061486546338c3218cc2f2518385420ad476d4f118c9a3c4289ec39508de384a89bc3a5207944ae0d082fe88bb117422b816322a9390e63e8e489907320c72151298d9a0b9a1fdc19d07f53c061e083bf1e0101ee921807aa20b368c6c883e91a0d43ce26e83aea1e305a40b08428a1df00d45ed83bf00be43ca872c04303a541b62d485ea9833368c82b83bd20d91a7660c869ca1bb41ec71983e320ad435e0d890d586a61dfa867c72d0dc916ce0aa91fd243106160e385b31a460a746af41838306064c0c25093807e424a78ec901060e23d278bc9ff0616279276ac06f03e9390e78b8e4305423b5278dcf1b1e3a3c2c1ef8f26a19b01cc88a50cb8b6634e2864c37b2183297c2f44c178b56305a6c6cd8d1b4a0eec6c250af9d2a321c75b50918c8e16ac2f24ee59dc63b94694503587d20fe2772c3bd1dc9408e0198d2ca0230e942224ff781fa0a1a7bbc3bf0782410278fc10308513c6e86083e107d63c6278ac7410bd13c462b685e91e1f1dbc3ab4ef387c641ea773c3271fa531461538c508903120408b4edd87fe444a76bc069076d3a7e2c580ed04ed314e0768c529ccb07048484c67806a319a16ec59105b91bde14c86f68503128414045a78956169a292c26d0a491cf6258873c8e9715443a54e4b8ca2476a6e7c1b323c1373623891fe9b53497c8664c31895e30c2693c03b2125311601f8c44989f12b4627452f807214ba616c3671859348606091d29a3b055c8f64ced836647ea66fc465234933761b3910499ab0b0c9324bdb806a2f6a088c2030221089e021822699a30d3491e4ccd8362472a3c4c3830f111da60db8768998b33146668855068a1f6a666c34706a61efa662c83b10e20d343e04cbb81f2049a617c4ad008630ba659c4bf22dd137e26f84e10c8932be2cc82bb0b810b962e682e49957088419f4497892e123c2834ca980e20ed264cc4e7076d323603681ac990f10e421f8eae9907320c14f829d1d41320e73282b51f8931f663e8fd5056a39a263ec29f053a3ada634c00903fa07e46374c6783f642bc03d45258a4a2e62631c59d0511) (ReplayFast.packedGroup 6 0x3c45f9800918be07e41b5836d13b500361b9828d01e22fcc004800d0496317c0fc82d7039e11f4289424b801a0dcc0788bf306de0da4138874f04e600ec01a8b9901162d7c11e80e1058e32841338ca50a2e15ac125427386e60a340788bf303aa12d40fb9293194109c61b9828d01e22fcc360827508fa12140ea800504ed00361b9828d01e22fcc00486990d5e1b041388c5f04ea0b7c242827704e600340ef821884e30b5c2a1800504e10b7e34c82df04eb1b043578373051a03c4712821f01160034163827504ed0b7e34c86c106e60a3400484850a32146c28b827305be0da41b589eb19422cf41af858d0b0627ca2c6c6510a210dce0788bf300120dac1b6836f06e6163463c8297139916361b9836b06de31e41938565986a4a64118822f19224de4650437381e22fcc1b5836d18924a0c2d19215192a1de45e640f3868e0c2c2d840f18e7a31244aa8b3d00120dac1af836d06d2259462f82d704722e6411d822d0aca31e46508c3515460a3c940837306ea091c12286b30d8a09c413980f301e2163c2c6910892cb1cf46248cd5179a03b44b2828d058a32942c5873d189208ec11682390aca328461a86571731259666a8bcd0e7a31241b581a50472159463c818917320a640ba896492ab26f44aa8b47189125564de8c7919aa2f341b581a506de08e42b28955173126f64de873d18921596116856518f11cf6136823b19421cf463c49bd98be0dac1b6836f06d228fc520830913791cf61b5836d0b462dec4b98c95194a1cf45e6537987d22e624aac18902ea25529bbc4d70a0514161b5836d05720a0a13ac58b1949079e26b82d7040214143a386a50d82079c00582748c67192c188877f0dce18cc372441d81de10dc2c4841ca12301440594e0f860e09ac2e685f11c1e1dac8484193860e09ac0c94e0f8d921b54707537582be06329b1c0af031d059e0b39362a6a701149a94bcb990a31ec21d8bcaa6e708bc19f5371898a15229b7c30b23f94db618d8380867b05a4301833ca6d7138c94a536994be178a9b3c491094616ea9b2c4cb07314d7e1c784c526bd4d8e0b1802c88bf117c25251e782d2479a9b0c47b08ee2c729afc52309494d7611d823d17090f4e23d8477011a14741e9535ba25e31ea018c20700614d6615a8c30a6af10fc15a8112a6ab11dc23c858908314d4e04b802c874f11ec23c83a6a6a3081c6225151a2a24d3e23b847901de106a9a6c0ff00593e6602f83a89e03164413a4c0d8e061a8c5ed4b3f80ba2cfa125c611096214ea060c0c10495150e0fc82d7039a144c34c8485181914fe024806701010f2e29f8542814302841e544ef80e613ba697cf991f3a0efc6a645eb9a5e3c042f54d35829a052c0c244ef89de0eda697cd351a5a0eec697534b8926122c286524d8b3a0a128eccd1d23b249328e2d1c523062a0c2d58b0c904b4d2c45188b90b5a20929a5d183113e16ac40e53499d623a5c1ef8ea4a30716a48c1459b8b3e166c3224f05885e3c12790c4331e41389e7138e3107be38629a3c4e503e94d162ca85930c8948ae0d9864f24560dfa8e3c1b3238d467e060919ea47f15540ef8780a43f150490f40db8366036a787cf0f2589036e91f80da8d6f13ec32680bb220e1adc66e4c2d8c6e15d2225c55506ce11dc37386eb0dc61c9c616873f0896110a22fc02507b51086210845ea68712dc398858b16a5457e2a880bb22bd4c4e9898a06a6830ecc931933f89d6191299ec4df0a0d4cd68e59334a67712240ed5329a4ae4ca299cc42d0872420a99bc12102360dbc06581ad02b647d299ac0b5144216bc518533389f22752998c1c104b146ee0d991baa42713e490992c4a63b4c74508532f86960d44560532d83660df2995c12303214c6627c855126321782994cae706862b3a988c14b03214b1632692c4a02304bc808424b8aaa46ac988824a87f7153c32684f90aea1d5c3ae872707f54c9e91f80d8a64b04d40a741d3807e30840e95323a0a210c482643fb8e2e0fea990c4950a0d4c7e27c85e8a5b34b6482c520589324812808c5cb20214c764e88a09141e237492d89f8a637052c1c053199e1e15d298bc1a303194c560348080a6272884860c4f9143d198e860837e832706540c98662a6231c5c35e4119897610d40779268822704640028112a61f10ec21a8e289f6f03bc0768fb6a61b0d1c4a1530b93da251c1a289f8a6132514501834d13d526de1a389b6a60f13f42b8473d80721cf296fc4bb25bd4b3e29992ce986300d461852ef896a349a317c5d50c5d47262fc91c8a19b13bc8664edd8a4e3b72929c38f24a52aa69779307061a0c54554530795620c24572530588063262981c201040e3b1a7aecf5d03fa3bba980cf57200607f4774420f841e1ab437348a9915222bc20a889ca5ff012c85d52fd80ce4b6a97dc09f08a605aa521ca4314920d144ac52d9a10610d475b4e459c8a4b647264e45886610fc72252f986162782788c5cd09f63c4297bc1b125a945a68b2916902f6082497352e588c2266a8b4cd3f22d24ba40ba8e4903f639626a2cd4525ca08240fd8f80a5eb08ec16944e989d207c2979d2f3257d4bbe4fc8a0f0616277a96ad2ef257d4b2e13c91709eff4b544ff4da389f24b2a6a4cd491f0a3cac0fd8da29a933dfc69b81fd1a913dfe1048f7e8ad3139c2018568a5e7)) (q (ReplayFast.packedGroup 6 0x185469f402184b6008266fc38f072213da660c38b071e116443488590792119c2249044994b02a40c048658b962192010c25f004132861c5838d20d20ef482945af821a16bc8c34c9587160e443f4d029205a10b480b402180421fa2224c39510c10086648885d0f4600842248c9510da21cc324838b071e03c429c8d831b2648cc1f18c9d8eba19ec06b4c95992a1e8a224c38f0722112427b8868992b01e442c4449889232449294021804200640404c918ace0e341c780cf081131e61c5839118f2412c21b8e9298f30e341c88c5f0776418421a8e9a98bf41f421a8eae98931284247919d0b810e9611f888d0f9e1f1c2078027071600641c6838f081602cc3e48395074a383481e83e72071229e20a904a911b1164205838b071a0e3c61a83951892223462f8c210a8a229c1d2903907ca410262fc38b071a40f41d288a698930e541c5838f072211848259045082a0f244454c35871e0e4443a887d08c20f248398c2d882a21ea22cc15f08b130961ca8c0c984311b423088b4981b0e2c1c68bf3a0a235fc412c3bf207920761c5838f0adb160c3c5423f8f9a00ae01581930b0600ac0c9823f02be226c23b815d108e17cc1b181a3113a152c44e8533112e227c32685cb10f21cfc27c856c8a970e341c7854b0a9e1024444419387160e3c3c5402b81ca08fc0c380a302ba211c0d1802100321ea401588610326225c44f812f0c9e20b44128343103a02043554825904a47720c9c151036605744238363034620940af889b08ee028c90b402b847e068c41281870146057c44d847702ba211c2f9836302a21284015848f00320e045f99217233a0c7c40e8289113e170441681db178a064a5f9c31f112e04bc4164825871a0e3c05d80bd104908fe11f8bf310392fee06790c297e7048c0c648259112430c405423f89420a34247823f0b86228c22c889b17e60d44430826308ce03c444e8539104a422a5f9c4a1051a123c11f85c3104a425211fc28d0942123c2e0862b047e17ec9128237229508fe146848f09421704315802b051206340c7823f02963ea23a2c5ef19be191c2d4872b0e892fc682591cd20fd2f5e2cf842294e30d4c28949898a2626245384bcd9d123bf415a9036978b2f14158861e978b2f14726829b1c752f1614c82b31dbd2e661fe83cc970713ac94a4b5f863e45b25a3d2c319d12cf61a3925095af0fbc1f18cc8958f0fb41f18cc08a3f147c290864494c349148e949b7897629824c7c98f130b26dc4c2835315ad26de1a289b695474b7496f8f0b09523c22530c04323de0e5a063c36f018e027c0d64a4186aa2b1a51fc3271e9928ce72482991db527ae2cb935e939b236c18588d684df0c9c137821e937f12ec612407d80fa0e6a4dec5a9201525fe1868a60852b04d476a41e78b160a540f34965869609ac87f92372421255611682588d530eac3548bfa801f0fbc00783f11f711de61fe84ee8e9f026c20083d68a0f125424685068cdf1614287400f87e2003c8ca8e6681eb28cc1fe90b30022004c8d183b680af0ff41db400f801e00541cd400f8ef219bc03b83a102160fa41f78533014603d4944915507324d941cd800f00ae3f1a07ac77922aa19bc08583e90a66028c94480f50732015e24583a114660e6c009805707b23f341fb874e81eb01dc1d08fc707324d9407a839a8ef312341cc474f9db23f0460683aa8e7b0fdc1d5466f87e246846ad465f853e0ac415a8e608c3f187c14e82af1f65187e74582971cd516c614693348b1f40c421f90148b1b46dc06b45658b964c7a2a1c1af01524402297c3550b56187a292c345237906060a9834d0301146e24590e68a3308248774513a4fa262495b897e893b12f41bac57f0a910dce04b8b6686bf16741454197891a152206ec0472699035e06b819701b90d6632686e70dd21dbc3ac8c2d0bd10d5e325815508d6086a139c649257109262a881df04e60922198c34b1c1d0c6688c8d2085bf057c88582db847a063a16cc19501b109d619882e684e74ad41714271a1962762125c4151ffd091e1c580f10f15091607b8f00846b190497e82fc843b148c1ed42198a4a2e0a0f2c4bb095e3faa0f1c4b3095a12dc84641e1895a4b820e7c03b03aa19bc05541738932124428440f3893e12442a440f1893a123c2a440a583864cc2042c0a503c9003663c836b06de15941b9828d01e22fcc004836b06da00341938c490b4609b464a803b010a32945eb8bbf18be2f340fc817501de30840e64085842603c40068327189209b4051824117e600ec1b6836b0b4632541b9828d001212e43ad85890d421a7c34287530da614bc5e682b917e2317c24a81f9010a03cc2ef9175193903ce5e28318810b03c45f9800d064e3124136836d06d6168c64a803b0eb61a84342852f179a0dcc14682b918be00240fc869f0ea61a64357858909720e2411a81b901e6021434b81e3043902161b78369042e26fa006c37301e22fcc1b5836d001a31242d1826d192a00ec04282b917ae09cc5e68ca50d421a14297408586da0dac0068c490b4632541c480f117e609b401d823506e60a3400481b9167a0d7c62f81f9039a1a64350869f0d5e19c436f8219043e091c122851b039e078416d82d90cbe0214074828b0b3232941258173033e1d0c1ba860d06b1092e1ad80ab06ae18340d99108839f) (ReplayFast.packedGroup 6 0x1ebc250848f032616ec0788363048e00ac1b183f30042215c90c841511590d8e3e4846d0f721f720c9c363071a08c411e84970bf6189c015920d19be1f4c237848f0bf645c42a581930f5e12841c5838f0b8232bc9658833061615568518dfa892f123c1b185fb071a08c48b8920d0a66337c01587af08c2189c33088730792125c208886f19221e943e3454b870232bc313438d86c60e2c1c7878b004e0064117920d16cd0d8e66f802b00422134230838d06c60fce1c5838f072241cc82583e120fd0d8e015802119be0d8c426438d8056118411e838d07160e3c1c8907320960f8c714438d805600841b1c4151091091e2d4927e847f414470a83e7208d00ae015823f11461f34123889d0042211c2fd87af0942123c31486270a6608c42e0914d22e24b2c0d18caf105a152c1c0819306164bda123c021108e08fc45185fb0a8a18a211fc23f0042211c303836307220e3c8f3889b08ce009c00c816d0f521ecc059840f113a16cc123819286c714e444e8533071e009c1c580190f1608fc0b68157881e02ca010c7af06c60e341f9864702ae1f343ec84591136119c0108539113a102c444872d0aaa1f3a010c3f302ae0e343ec87af0c8e1f3422c889b08ce11dc2f883630fae474439586e10efa1d0c59e80210326202c2a8826311391f5e3e68459113611dc2f8836307922224648840b101622742a885108f9f097c405415787e611b43d785a90942123c0ab85bb07160e3c83c905507c60f84713823d21150fce0ab838d0fba228c3dc83f302ae0e3422c87dc8f73116461047b3871e399c710840b1cd51ea605180a91cce103c3d443f3914622d44378886871b0fcc2f8838c87e7055c3e487b8871b055c3e487af0f720e343168e6707e61ecc96647c988e611bc45147b98f5e0e340ab8e6707e6193c96687b90f6702a413287b28f7305b40ab838b071e0d341238193036247e4299878a871b054c0b680270032028c05982610326193c1a2821a846f316c812901907be40ba0abccdf046e1ee42348157071a125c2088c91004e00640b680b308d21ebc1c5838f0f1614cc3d2886f0f52202c3d3889c8f4b21fc40287a50f4f19342a144978f5e0e2c206849710ea223c44484f9072a41421c6c157046e1ee423483f70792125c1c5838d071e411482e9075077630d443c41578f7208dc1318027003205b420780b308160e2c1c88193068a055c3e487a710ea222c0548395082a38423e4c46907923474399869322f6042c439415788d2055c44491d90f511ee611b87b908c208fa3dcc2370be611dc1b187af047e21ec01081930fd61f3c3dc91b30f92102c3eb87c70c9a13e42a890bc8fd70e2c1c783a5092e45f443e878b032208ec0a48c251a8a1faa43ec23d189218aa43dc23710f619f443e487b846e1ccc3c6886f10f521f61c5838f072221bc61a887b1922103420a88050f4a41cc82583e319d921be3d7838b07220e54437904b082a222c20588a9092e13e4828487387160e3c1c8904520e610d475147d98fb21eba11bc873046e2204457889b0f5e0e2c1c7849710fa0e5427c90bf208d2206457889b0f5e0e2c24b887d072a13e482b423790e622bc44d83250f5e0e2c1c8849710fa22441ca84f9110241348288237085e10c47ce8c9520b23c4c1938bbf1f752246457889b0f5e0e2c1c7849710fa0e5427c904707ce4142440c8af11361ebc1c5849710fa0e5427c8e1490e7151444d8027071600641c7840f0f1621a644680b28fb3172c44b47af90d2103c434840b1122227c44087af08b221bc45847af913e22043d78027071600643ec80b323f521a644f84a1091e220424b88730b7622e443488b108b21f64238838b071a0e448358c790292365c60683c1077a383a439ccdf10d222c2437c38b071e11841e48395208921b66bf8d8907763672434c881113e0e2c1c88461072a229c45548658c9a4c62430c8771999091e0138019071e098c13080b3048d1f3e2e587ce90bb0c1490748598bf6189a2d9c1b10ca216ca41ec3e3204d207653e932c90030f2487b417f836205540bf461b8bde192c30d47c3a44233423d1c4bb21c91ac6352806084ef0c9c13b86b122851c560ae833883a703bc0e9441f88f211dc20f44dd836e12d428a923503a911262c1854887e7098c0c9427394e22622030c4dd00c1064e42c886104e621cc66f88690f460084400840d10ba0f2469087150e2220743e18469032614cc22483f2903b2184139887319be21a40108801229620f440e91b290c303943d1481d88c221823d1c02104ce20740138019016605b41d2427384e61f0c303886510da03c429c87a290cb3304205885c8f47064c05182730f8611644348467004220041c7907707922174205840d10da1e8c42c864924ba328464e42738c0e09cc2c180f084e70084400838f072209cc1a6883d23ce219442e840b10da1bbc20687a290cb21a4239802110020f248d290f684e709cc436816d004e0e2c00c838f081e02cc3c542738042200437787a304e6103442e4273804220042a8864908e60e3c1c8847b238221a48f3883d04e61df492c886510dd008612e80208cbf197c30f4ed985e207d2420c38f072221048f3887c9d374b9c10492e89cd70f244444e67871e091a730cf29053a3f42707c38b071a0e44833903f085a418a6adcd491a8a))) (q (q (ReplayFast.packedGroup 6 0x20c41ab87bc8c3b070438a84db0efa1874146830506463d4a3bec1c503860ce40ae833b0bda12840df87e70fe21ed41abc1b108d60d5c2de91f88c3b136c25081c503860cec2f6833902ba07040df815109221e543e087bb0fa2192c18483790dd61b94370876308c61df430e91c30b4a0f84168839d1ebd118e23187ca8f8f102c42d47a5836247e23cac4a10f2a11c423588988f2b07047b244db84c2136a3c9c26b1e891c560e281c103860cec19c863b225516be0a985ae8b7b14cc608450b8ffa02d2284c1c503822d7a26dc4db04c61f7c405801f10aa22dc3fb84910932142c44185b30f3213f43ec44db89b6098c2de84910932007c28444db84c616f41c081bf0922127c38a84db028e46743e385490f4a2f343f0471584c605ca26dc2630b7a1f7c3f98649014a15443c98367038a06fc0e081c310161f942f88715047a1e946458fb11ed240cc6bb8f971dfa144402e84af042e136a38ac1bf038603cc12045bd8b7a1c548ce87e08e2b07140e1834b06aa1f9438a87b48b7b467413180a5094612442de87950ff602d44108a950ffb1adc40b47fb838a06fc98d8bc48ff315241204795838a070c3cd834b06aa1e7c38a87948fbf06fc248849f038615243eed2a704811f660e281c30fb9142628487988fa70c740e281c122d91f3e09187c98fc20c2440b47b78a664b523ccc1bf038234fa3c6cf5b201207f4776456f8ade46b459c477f83664afa3bbc31509f60e420bfc4650f1902960bf825f01491cb603c80da8c3f06fc0e0861b9d3633e467b4619a6ce0b4200fc01f002e0202052c25d014a10422e1c34726590a7e2998240814b033c2b380a482ff05fc14f85c30a8a205423688088b87124400b817f053e42cc401849f004a102c1ec85c30f32007c0df81c10b0a1cb43ef8d4900f20f941f58d7a8b8709940bf429f82fe124400b840b100e200c8599205101220341ca913682ff07140df85c302fe1f343fe861f0f6e186414f861b0ff10a7e3e987ff068607140df90311df20a7c7d646198b8605fc40484610c31187e0bf87cd0ffa170c3e987ff102219440e281bf03621ddc1a282d1059a042c180861e8eef1fe43bb810d10111dde0bf87cd0ffa1f4c3ff87f9069e06c440886510eee187e1bd86eb0d2245ec0bf85c308d218667b6880e82ff170c3e987ff102a18643db81b106a605fc3fc877f0dd61b8c34886d50f9e203c25087fd19a21f2408582a10c3d1f3e3e987ff03621dfc372876306a611ac2f78e2f102505fe40a87d30ffe18643db83530362170c0e281bf0f9e4354375869105a2042c3e487fd0942203c235817e8f931f4c3ff87c922f51f3e2e181c5037e2ee230cc5c3038a06fc30c83010fb21dde3e987ff0622204a30cc81510221ddc3fc87d30ffe202c3fe8347167214e440587fd0be21f4c3ff83470ca21b943b187cf0c311dde2e181c5037e186e09182d08b871f4c3ff8777102a170c1a983470f6e202c3fe45c390221ddc2e188150b4a1f4c3ff86510c361edc40587fd0a7217c430c87850dda2ce40e281bf06021f5a30dc777102a16943e987ff105a203c3fd861a905b1f4c3ff88110eee20542d2865109421ff42f887c910c11fee3c286ed1999170e25184910b85186e235861a8eff1f4c3ff8351038a07043bf8301060645b43fd480b838a070c38a4805894612442e047778eee1f4c133477790221ddc0df8491038212643ef80e70fd7142469f47778b4a1f4c3ff8651038a06fc0e191710ffa0d0c1a287f90f6e204c09182cb06020c743fd87df0b9a13ec2f187770dda4afc0d9916b0f311f5e09182ca8fa71f5c3e987fd094607142488381233a1fe413188110fbe0c7c40981730ff613ec13585c11fa91f766a983271ab91f5e0e281bf0b4a1f5c7d487d9859a1fe23ebc7d706421fe23ebc8090b5a204a3e9d19d038a070c38a87b7094612443fc9171102a0d541c087d30fae170c30fc1c5037e187c77f47d7902a1f4c3db87f906aa128c0df84910382051c2de87df1ed63bfc0fd8d788fa71fe43e7c5ab102512860b484a08f9b07140e191708f9311c440447c7864216fa06dc64f01b51ee604b91de8f671a043d7cb8321b51ea621d84351ff908d62ae82348f4b1fcc29c87f68efb192c43b83788e872fc471483e920e51cb6040804b008a15b2301c7e50f3e01e441f45b38fee1ec403c88828a970d3453f44a1838a070c3018340892f06c40d787a0891f4a9c22cc1bf03860fce2c18240874b0e941a8834f13550e9654b835312d50e463288b3a871f0e3c6b683bf202d0e3e1de83bb1ae90e3625b839687170efc7f143638cf21ba41bb43199aca0eec6b44247877a0f047f941998aa20c6495e4157857a4c92078c63d0c4d00ae1e08fa0804f153c96240218b9610542218199229d006600c836307160e3c01380212089009e1c7839120e500860158395004230b4420401981e200ac01087af0942123c0138019071e0e441b1838d23ce337c22c85bb10ae16a40ab8246871b0d8c078840b00561ebc250848f071a16ec1d285a9048e009c00c840f10d1091e1c58246874b22d41e48894871b0d8c013801901e2103c015888d016603c41c7838b0a8a48a21b1c0f1005611bc1d24247a0aa0f8c71841938b9a0c2c2f240f187220e3c01080f110a2479c01588af08c221bc43f40f18056) (ReplayFast.packedGroup 6 0x128400f91110f3112861ba82630fe6128432687f48aa7160c8854543814a147612182668943034c05281bf0386150c953829e88b311641bac0d306e91166052919d04c612841a488210fc2142422c84db8d6e02d2250c007038a070c8b8919d0942142441344a1800e07140e191710fca20640528029037e070400b81df108a049c0868e39052e393a24bc4fb0f5911663de8349102d0eb60df81c30fb90dd6052824305bb123c13340f388f211dc452408d8816099a003c007014a06fc0e1837505ba160c04687f70fca0994120879701460eb2046c2dd0b0a160c04681bf0922070400b840f003e42cc0798d490b660f841f28d7e889b039c69f437589b61f9c43880f305bb136c0528243037e124424f81c304ce152410dc0e5048103ce0df81c1081e086a046c00709b6029412181bf0382023407987e710e21f041ba82670437007c22c823d0b0a356a079c0f309b633141ba80a50486009424f82670cce007c10d858505ba180c1a385b285bb06fc0e08d311a8607f46c840f3892e192c16e87e50f7e03cc00c84db014a090c25181bf0922127c0e0849904ce007c226845f1ec63bd40fd8d70892f136c0528243037e07043fb87db06ea099c231c01f0b0a34fa1bac1bf0922127c0e180af04ca1fe216ec2dd01e706fc248849f038609941ba826501e61ed2228c49109322d0a16ec4db014a090c133845105ba1ed2228c019003e17c432584a3037e124424f81c10932113422f8f631dea35c40fd87f10f2e4cb423386eb0dc24742226c01f014a06fc0e08aa1014616146e78d3f0f2d0e7609a82fe86eb02bc3fc421b8fee0d1c3f240d5861e1f3a046c08d09b6001c0b68cc501aa03cc3f3821b0fc903ce0df8491038212640e187df01e6090407087ea81ab136c0b68cc501aa1f9413282dd837e07040e1801f254e34fc2c0824081ab136c10d82dd06ea0354238885e81ab03543f3437589b606fc0e180a30ff6090216ec4db04ca125a06ac1810d1e19e40b680a5037e070413287a1254e02ec06a8dd703f6370a10dc473199a1b943b1864b02a606fc0e18b3d0b7a086a046c4db000e05b46628025093e215404682dd0816103c00f83d90b6635c216ec15309b621c40df8491093e070c45b86510436028c3fc408d88de2282003c4db014a07140e184a106760ce438a85ed02a2057416e88710fee20e445987db061206c40ef8007011a0d5e234844e811b029439787330d761bb48cf92bf1126102c45b4007838606fc0038241038a070c19c815d004a005c5b3400785ba1fdc38a8839038a070c19c815d0fb602940ef81c1047a001c1ba8dd6800f0b743fb8715107207140e1833902ba1f6c11e80a503be070400383751ba1001e16e84db10e207140e1833902ba1f6c1a788230fee1c5441c823d014a077c18481c10a3a0234003835706ea374c6ea8de70dee0b1c6d543758922127c2a4826501521ec21abc1bf038236fc75f8ecd02ea0b1c71c4007864a450c35786990d661b1416e84db10e207140e1833902ba1f6c1a787f70e2a20e411e80a503be06fc0e080071b7e05ec3ca4007838a07043ad80070076374a16ec1c503860ce40ae871509b602941ab861d0efa077c22687c106120b741ba823d038a070c19c815d09b61f041a887bb0942118c0e281bf0382070c7a58f3b1d8e3d5c1ce8517011a184437b8f83058e395a1bac01906a2029425081df0946124424f8499047a117c25083250946071401481bf0382070c7bd8ec51e6e3d2425a85170cda10a47bc42dd8032136c0e281c3067205741ab861d0e2a1df422687c10612029425081df02a20cec2f68325094606fc248849f0932090422f87c106a21eec0e281bf0382070c16e8dbf1ba637446ee87d91baa147404686b30d5e1bdc36286991b560b1c6f380070eb50b763e08351014a1f440e281c103860dd4349803b0c323cdc7a480871c4a11f42a982dd039e11443c086bf0e6518660e081c3228618641f18f3488c7118c3e84693837e07040e18ebb22863b121bac6190d5e1a64248849f03821a4c3a88bc106ea3dc2349c1bf03823b141f18ec28c33005c85d444d814a136c0e281c3067205741ab861d0e2a1df40ef84a1064a06fc0e0835306aa113434982410c321ff43fd8dbe8ffb0d540e281c103861ff46e98dd11bba1f6428e808d0d5e1bdc34c8dab0ea22e946ec47fd86a61fee248849f0a9202a413287a08fb307040e18dd1228637723cac1bf03823b1c6f080170ea22f047b790b51f011a4e11e839d89420c940e281bf092207040e18ecb1e9e3cfc30c8f7b0a3a02348a186f70d5e396c34c839d0ea23dca226c4a109b60d4c433846b06aa070c0df85330c220904349844d092e099429c886a8d27128419284a3038a00a40df81c103863aec7988f41096a492c79a804305ba10a479c444d837e070c2998241094207042268ecd24963b0c30c83e11d89186600c84a30922127c24c845e889b006428b81bf038614cc12080a309420c9425181c50922127c0e08499096a11347a8924b1e8e1d4434c86af2286117c7a4444d8942136c433881b038a070c19c8151067617b419281bf0cda1134399869302fa042c30c466d8b2219b416e477d90520d4c3de461d8fce0d4c3da435789b602941ab861d03be1df21abc1c503860ce40ae833b0bda1c5425081bf1052)) (q (ReplayFast.packedGroup 6 0xcc03f446389ce4cfa00cc019243d037600c80dc88bf00649a941678032059a22cc01911f9114600c9336889b00648f543cb80320f2a210c01925c5103e00c91fe875b00642af4375803247d21b3c0190ac10cb600c91ae8657006473243298032445a172c019215504ce00c8132805b006401642e18032129216ec4f90bc10a060048c0504022fba139cdd503fa37f2135c1a50c89092632585c2842f119c400421586e209ca0f0c64d0ac900c62578030839702f48e3401f803e34f2012c4a30049072601d875a838712ec0f041b5863e4c920cfc4af26a105ce04b909082c7058c210412d81fa1412065c01904860294065412b88d6466a06ac64b23b500a6323906c804b1754140401f840a3d6200bc343256d001e06a840b037e0354003854504ca007c24f802507b2472401481c10256005c23187f08257035401481bf0382118c3f64017879200a48128491002e42cc62d40d5836a067c095801f000e02941b381bf038602bc06a8241239214cc0b987e70fe61fc42a8865108ee17cc3f7812d0fe905ce0df8029033e07040b9844c836b09840cfc1b50a860e040958029014a07140e087f3064220840e4819f106907262848542836b150c2848543070206d43f18029037e07040b9814d1a7d06d62a181b50392467405283810396136c3f041cb860204ac01480a5038a070413590ff1e8a1b640ef86cd24861fba0e4c01f000e150c16f8381025600a405281c503821fc419081df0f26207a0dac12b0a860e0401480a5038a07043cb83210a121e6c3ce819f83be1e4a096c5cb0a2104ae0e281c3000e45c4095879f005204b4131883b0fca06cc0da867910a61ba418a928e825b070c0e2800722e2067c05180a502561e7c05d8029109e4954096419f838a070c003917102561e7c01480a5037e09042998545109e15448dd812d825a20ea095c0a5038a070c0039171081e213c130883b0052007c2488025093e005c20683d9108642cc8e48c5b0332212a079c00f1bd5035600f849f21424d8a014c0d5003e00a40df81c108a2039c8b5814b1a49035600f8029015e001c0e18261038a45c43f287e706864cac3f04029803e001c05281c5037e070c09580290392035407981b30686151412087e1014633b433c86e902460b2c180837f0c9e1fd2079c0d5033e1f9a06ac1c9033e04ac06a81cb1052218c05281df01e648e436786bb247e1f1a0e5c1cb0256001c25181c50922070418e813505fe18ec2e08f748397067c06a80f3014a00a40e281c10396077c8b68828839707140e081c31e660c9c7a140f3803e07140df81c1060245b441483050fae206a06ac029038a07041a180f3060245b4180801f038a06fc3e480d5059503ce0e480a5000e04ac0df81c301e6072c0ef85450482028c67681b30ce619e488d86e90f0218c41bf41cb814a02ec415872d106d03ce09580290392007c00381c50922009424f81c3002e102c1ec90b3239203cc19583291f1e3e2c1ef8f8c81e703cc0d98007037e070c2a282410146029405d800706ce07140e092092436485a0e4c019033e00a4003812b014a128c248849f09321e841a1879b0a8a442c22f87970392077c3e9879c8393071424881c1002e07241938f4f1e920f848598f46839312440e081c3002e3cdc79f83e121663cd2014c1c50386001c8b88853038a070c00391710f3e067c41d81b3025600a43f2831506fe1bac33d81b58386001c05281bf0a8a09040518cec833f098c0954029800e07140e19171094600a424880170c9e20ec8598381233a05340a588050c0621148aa8d1a8257150c095812d814a07140e1800722e21e7c42787e50a12209c35b88528257150c8ce854307020b7409587f3025a142441a412d814a07140df81c1093209ac0ef8ebd05620abc7a88e4f221e3d3410481471a7504ae2a182dd014a07140df81c1093204ac3cb85090f3a09ac0ef8ebd05623d4488784971e9904ae0528551003e001c2a182df05ba0d9c095812d0c9a14243f1883109f611dc2f990bd0b9620ba096c01f000e0b7c0958509106d04ae00c80a50176128c24c8491093e117c1c0830104d6092417087f504d602941b381c5037e06d40e081c303be337460a8f311d7a3d2435c86bd042e085419581cb03920e1c366819f05c604b409585d10b9e44c2170c0a501760e0418081950fea077c66e92b505c10926052855106ce19342e68249065a0dd431c81950da20b92196c0a508ee1adc3f84249814a17cc19682490fe10dd62e6864d014a02ec2a88367038a18e439f867d0eaa497400780d885bb02943cd88210a861f84284850a803f007c228848f02e6007e1ba82dd003e06fc0e080e71a7e1ed200fc2dd06ea06fc0e087b5003e34fa16ec1c506ea06fc16e84a10f7620145e242dd85ba0dd40df81c104ca1f543da80e71a4a029424881c1002e0c743e590b30f8a1ef427e839525a50b760528243233a0b721bac1c50386001c8b880a503820dd41d6879f08b21eac0b9851d003e1e5c3cc83490f364db43ce87ad03be13ec51f8f3c8a3b02941d684590a3912860148017024d116624783ad875a099413081c3014a06fc22c87e70fe6039414f8e4a88b30eb41308007038a070c8b887e5068a1f9a1d6c0e508a206fc0e0844d037e0704073861f02f635121bac37508b2034c24c8263075a) (ReplayFast.packedGroup 6 0x253a446c4fd09f22802445d059087a4142444d13510851af60f582e0832f126c0cb429d853a0abc14b8e68853b3ebc14e8e868adf15bc35e8f0707ce371235ec3df07c637222b7cdc71e060fb478c41cf855e073a14dc1350add09be14d826e89470d2c25145ff80821af20c9c64f03250b7632682dc8b8710fc2e1427f8bfe09fa41cc59918991b9609a86e48bfb168441c41638bfa058a421c1dd1085207627686448f4b06bc40e4085837202123a2c3530f4916ce23287448a5f191c2974535855e0ac473e42458b662aac1868aee817f02fc29a824485cb0bec8f882e4901b20340e082f6910f49ac4c847dd88621f74827488380364452440caf106aa263243fc2f705fa07142ea444da3e2113243eca75235628d2379c6f30a7521ee51092f913f521e61f08ff8906f20dc0d64877820a06b213fc27f067521d6006887507d60fb45d8487599c60fbc5d4487398e600341f78b9090e3251c508835313f121be4c8830d12e921a61f48ff890cf21a4433486b8b96278a434d30906a60d144fb486792a64c344a2486384fa0ce22a5c54b14d1005e00b8a40842f29fc10b8a7890c3319c5b7485f868a2b3a42dc85b1a060f84684485b87de0f8c6c947dba1021f6c8bc86ba90af25a45398353151921560068ac7011518ce1a8863290a717ac3dd82af071d214604f83d6909f165c168460582be1812426c1b106fd212e1878315016921262fd86248c0b0694135815d0c09211e42388491df608146ba4849840e082c69548479fba3b841048d60907f20fc7708ec104023bea41fc83f040e07e47b34437887e10dc80943798c9e0de2422c125023a00b20ffc009108a07fc0fc8b4a908b00245ac81fb17dd1a7634e81d4908700248ae48419952433491d83b289bb0e1c26e483f9ea607f47ee483b9df235cc104902c90730cd4082828a84330864045483782ce1cba1e6c023079920d66b3900304123ba2419d0df0e7520c613c87e6905f193c966482da68a16ea415cf551dc607f47f548298402081c761482783f23e1a139c2731b81208e1b581ac8cf3279c33c4821821e044c1ca8fb680f700d403d47df88761f7a40fc95112820c2c4a2481b840e41ea40cc489092a16ea40bc05f00ba3d8240ac0710769204e7ef8df507de3f6233cc679016a0c544bf481193d2280c1858a30901f01d422c480d8baa0bea405c5d523c5202600e840501a1201e21e8d7e900b175417f41a98352053a401c64d0bd1200625b84bb259e3cba3ffc097081114c631d85308ffb3fb46b583bd1fe914c629885d48c0b147c302434182c206b408083408ff74d1490e47f99b6e4c3c70947f78b3645523fac07107711fce9a285c1091217623f8c06f03dd1fbe2e6936e8fdb1174211470f8e1e1aaa3f5c5d50c89129613c84a48fc31f8468383c11c391f9e18e91e28fcb45740fa47e38c8a45742ea81f48fc3383470a83bf19fd1f7e3d5908a8fbb10ec35d47db8d7610fc840444f88d2113a290c5210bfe0b823ecc3c1077e40ec821842f20791f5e49788f9125a240c19889088fab124c3d647d19bfe37e41f28dfa8f9f36e467a83c11b651f2e2cd87c9820645523e3d27b1d491f166d98dbb07c236d23e0c7c1087610f47f747c19fd210fc80347bf887239da3dec463076d1eee3dd8e951a3e0ef474e47bb8f760f041dd8d188f77345c1df8e8c8f6339dc80384371ff917562eb85d505c114ae29586448f5b126c2ec47ab887e10f482945c58b3a17120d3c1a70e1e053a3d0cb53022d1e7e60c8f771b060eec6c5402b9a5e1e7c0158d4e8f3f0eec1de8d528f3704fc0d6438f871e1e6c80741e78bbe12ac0f3479d89da3b623cdd01f078235ba3cccfe1056a39b23cbcefb078234aa0a0c14124891e560a081ac8f270ab477f477d88b206b222dc16708b51ac616a86b08e9312e401f87488e670ccc12044e1a1b6138428643dd88aa14ac1ee420f841e0dfa19bc33704551b662fc816a8277013409d92450db202cc0c380648e5f027c1ed472d86da04d40d64715867e10aa387c11d024a032a26dc65f09b638fa372c31d255d1b660039245009a0dd4059466d88e219b2037c06f00d606b2368c3c1041226fa247c05f04160efc24746c5896e462a35fc2a118a51af621f873122760e3235dc6bb0d7a3ab421c8e908d7b10b42178e988d773aa47594693813a06b22cac3d907ae14ac22d457b8b761a3c2c985950af51a3e99085ba8cf3279c4e580b50616273a336c64723a918e62cd8f1e8c6301c41db41cf82ea073a30fc69b0cb2177230ec24d048117b625b85ec8c3312dc1de85ec8c0712542e045f383b6004488a4047808e049a2f6c2a11cb9173e5bf83dc8b870a849a145bd89f213f44a8455f8abe26822d9c315213d16be21485970bea189a2c0c36b0bf6118a2b7c2fd05fe0c74144456587360e6400890e0889f05541e483f50e1e1c4c39583f90c6a113a2b0c31509f615ba140cc690501157e946898a84df162c25886110a2e16d43b086af0d8209ba2a1c33f051514763258dce894311ac2504511835e11cc652407180e23232285c0a9221914265dd83db0a5618a2282d1630311136e77f82a11da50336066802c845300641148aa505c112961a081ad04ae4632251c5f10b5d12860aa914f219e435a000c0010016045224bc4b518cd12462fc8624891f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29dc4e98a9312d60e948b288db036208249798637219202d241dc83b161e265c2358b08984b35cc80a83c1205920ee41d8ef9136e405260ccb67029a08c411d862722e217e460c814b09b629dc4e9896b14da2a441a284690a1e20ea608d22d145d2e0e99c8c1096df11bc236895296cf08c411d8c2517062d9c5b74b8385722e0a612c23b1842052c26d850f113214aa610c23b1833052c1684c159e0a3c32608d04d085e41624d9c46d08de11844d9485f90be2b9a606c46d08de26825f9cf291e423c1a5f8d08920a210cc83e4beda5d635f42178d8495ab2ae41334ac7a65e2bc41a18ad488570964133433b958e4afa19cc33f08560cec19c859f21e12e0e18e8b8305a1163e2c78e84979b13ec2b84bc5a0a238b41f19074977713ec8834bb98bf2431c8c0845702ce068c5cc807497534aa42fe4b8385721c5435d4b6f82961aea5b3c42b067e43d22fec1f10fe217f44214b5f820e4bea5a9cd391e5a080c7664b4b887210b47914b4395721042577c0a901ad2b1e8d68570954f10ac65590f4900715c43ab876f100529160ba85bc915722ac21449f7948a27dc0ef8aa68e5f148c3974105820a0a1a55cc909155a2fea38ac7150b4520de2918401106d25e64d489a712f2256446486b71291236e77c8e3f02ee370a427c42b109e10a243dc3e307de41ea228c1e908a121be13c88310c760cea228c13508a2053a40fc375029d1b660f888430bf6077400481f103de1fc4421801b003a1b62282d1391b060fc467f4421840a082c7924417a5b245dc75584331d290e2e6c6906f20860efc82c4307876a0c620abc00702ae098c21083070cf20db48b690db264a18ec320811b18c64894117914a860f160c4f3823d02ae001c2c2838b08420c1c056910b0a1221e2183c5bf060e09c62d8827101690c1e8068fef07d6401a181c3070a0a0c441818ab8860f1414555830715dd055e20b81570a8a102c437451d8a3a207a122c24510f521be31485f90bee236a0abc58302ad14764378315061225ea0abc4170b0a055c2058ac682af1474131841704ca055c98e8aa910e223745078a11128e4c94503916d0b5202a41608e0a82af14742c282631a4a2aa44c4815722d914764f384178b06105c5a1813f04ca18a431f8b4a882f08e42c28d25168604fc13180a304ca097c28e840b23be304c1da9245082e0e3a5a5d24523bd2d0e11c8b431696098c13286292412436c33c82cb17be45fa5a5cb43035218a490485f9150221e25a1c2391686161469281a922c6098c051826504be14742059325102a21ec408881f08e20e545f94b438b0a349413180a304ca097c28e8319081632a40a7451d93f221c450888dd0a3a27022cac1ad0fee026c2ca4a87950e063a282c0b514ee0c2c53244218842141259ec4c305a518c603881ad0c62032401644218246108259dc5d521b52be68f289fc8fdf27e450789df1422251c3f78a068a0b048c2824421816202b4210469381321a4a567c0fd18c51fd61dc87f5003605aa563c78b157e2b163cf87e107e20fbc5f94abf87660ed43bdc4930ef50e2e11c8d2486330e2c1238318954302a49664a87a13a203a46dc3d50f15236647288db068e2362540c527220529f61f78d7e8fff02443ff48c1a55623044614857914e215a3e0c8db11760d4c47247bf8f8239bc3df8e7c87173fac1c58d6294e3026c0d649e793ce28d651a83ed07de401251acdff07d637ea43cca71146a0fac43c4a719fda40141ef8ffa94833fac6b182091dc528fe12f90cc889b02c4056844c946b3fa41f28fe493d3491405949e79fda3fa41f88df6939b0764268459b8b36108a379c2cd17da0b4a259c4b30de60e5a4e5c011077126264c489f913a20c44507489b930e226a4bac4ef12e926464db8fd88fe71fcc322498f939a238a4c4c84b15ca0c4c539498399f637f41048dc092ff137c1704975876632a427582fc9213159c067825888c7191423185d885f3175417c49039ca207ec68947998f323b8247ec101051122e629187ea916f0d7c145848d256122a6433898f115213ec44dc89b158a0d3457c4881874a220453b48a7916e2b9c1aa898a911f2b9427d8ae28a03229c447850115e1158657d8b0d140e2c2c56e854f0ac122de1a8834f134121de43b83b8916b28441a98946916714e49834543843a150c94248b1a4ae4ca454648af950e29cc51b8a8903322a02456cadd161e0d4c4cb48ab84fe05aa454c867131e13ec4c348a79852223a452ce4525ad228e0b3885089b72f1426d48a1853a3bea44ec88d1c2605e46d9489b930e2642446c17b02ea3a4a43bd13508c5208e31087ea8a8712342a145318c8214c23eec28923ee318a3edc0412311040608088768d771f6c35d843d0fb915568518555113a0f7c6fc47c7911a226a3e2c7c50f8e0fa41f78e8e820b041408088230509226605a889913a213ec544489989fe4cca445c52707b514ae85788991115149e293852a8d7b492435e451b8a364dc22a6c4890a99227e5c883ef18e522768518df6911b13fc4468af4913722344ff4899a15e321c21d9088912f0ff48d18ed68fd70db43f5473984f2456235ec7390c89105e1b5886686670ccc20b828a844b089435e489593de27ec1a38a22912727ec5118353129122461a98abe911f260c4d58347131916f62de89b509fe) (ReplayFast.packedGroup 6 0x3bcc82b4b439c0e40cc1f790168b9f041c04f84530b9d14c629887e696672ccc9804a15a44e06340d2815911fa0c7414544bb895e12ac2548f2e842b085425d8b5286b313e41ac40c583ba0312447c7c7111d27963e385bd1822333429c86e7145a27945128a150e4e4042599cf2503f23e023eac15b21421f5444546398c72320c2144b0988a60f5a569cd450c360fc46a44ab99cb60fbc6d54a919b4e0fac6d04a7187d60f847514a6b9b0635ec1f48cfe879b0f340e74a6381220342302c5d90c09290e1c18385207122de2188fe6901718842a084c510162cec2cc88b6903b07c427491351039270e08d832a9347345474382091c7d265e5c18bf09203160c4354421884236741038d328f272404153c793054e0a8c79449918ae626447d4836b0b3901fe0778431188d002e005807e8ae7488c29a445f9826117a199c1c10ae5095e04e833280d701ac12b43dd813e0f72252c36d09491f360d791528af712fc2bd4509812e1422114c7cd0451264629a8ff71f51260e84c8fee882f105c45282091a3525e63978a710439203e5e48ff7026a489a3ccd09d214a203c0c7432b83ba002419547939df20aac81845358a6a236c3cc87931c7d1e6615382a51c9914d63cc85351dde0acc71e492f906a29041f68982921726447704901a1363f6a46dc2a905460aac745489197da365a186c315061a2402443c05319751b2e95d86cb12160d14469486ba39a0662267c4cf0169217e5998415165d215628586ea9083398475943a5955a2fec1d2425784ae07ba23ec47d064514a629484088ac3407481683bb2029070e2b081c31e1a12ac784483d9cfe0ad480d483b961613ec586445f800e2f7c22f4823881a0eca401c3bb1ab11fa66c38d91077635ea3e7c621267918ce4d986328f4f004c0ed471f8e3e2c2423489968e3f1184237899a8def254405488e28d4f20f480d45d5806e010468645938abe41422b9c6210b6e22da2b4ca6b14e60d144b4455fa07a14646bf447d8baa0bfa0b2c33f02ca0f6a176c4f9100501b61b683b310824d0465483b5092a01b419a42eb85d60bb419a826b0359085610a847c8a97157c42f8891064a0d342af451395c62c641a9899c899f493c44344bb8566392223ec2b11b4a07ec7c3445796360d544cf4215856208240fe8d4a819b07f46874017819a144c10a8016874b43340f784e900d61022066c2150a96144a064c0c901990d0e1a18980873b04041af42ff873a0c8a0e7d2ed0e3d06660cc84c5195e0534003823b047a0e9428781cf0b7e17043038541092a165c17f836906e2098412d93450ad20e3c3f085eb063e07c40a581910f760abc0ba88db127d073e1908199074a0b1c2628caf029a05148a4823d032208ec02c80070462150431085b70032210c2678411079a034c5dc83d5039e21549a041cf8a1e0e3c3f0802b0bd61eec0438175039e16f423e84bb0dee3eea1d2c199098a0e942e085070b2e12542df86210a8232bc0a68007047608f4299830105fe0da4130825b268a10441ff8457063e07c40a581910f4e20ec6a28d3f22d24b9217fc593098a0c8c411813505fe0954133840d23ed0e961908199029a0c74163850f098a32bc1808145229208f411d908f00b20a342d28007046214cc2a086210b6e45c400c84d31086133c20883cd04ba2ee41ea86a7074a34fc2b946a783221f3c98586a725ca35122b9d1570fd215cc85c85cd10d50f362119155079a11722b9d1570fd2073425790b90d361964281864d0bca1dcc3ac85730aa2153c4e148db83221a9c30d897906ba455c36f869f17821d446c081fb1ee122de4218018913b298c35b89d0907b20f47054893855e0ac474c48599a8207f46c0483b94962c2c5868aaf0aa23c423d3c8dd141a251c50787a713812026487892f06a623220f9caad03e61faa3a5c0070a8e18f61948626866b06b419a88fc8c6725ac2348a908bfb4594612889d07823abc0ba8e2c8ac3070c25c84af20b1066611e93110331150e5f98b4b182911ae326874a874b10342b041998a1e0e945b3814d046208ec11e819906d2098412d919d0296150c319833f063e25e42fe863d1a7e20ec2358a228c7b1a9c31e8a228d4f45a46a2446b943a11ac612463d86aa274a319c369152a0a16141924d050a040420391f68a870da4003854710b2189c31d863d0bea0ca46318c1f11fa13c4011880883330e945b3814d047614cc0cc8543110230f469f89fb1446252451089d3036218ca2a1c0070462151c313863b0c7a18fc2fa83290bf6318c60f84f1003a0ed4267c40d04fb2424133419991b605341d28b6704620c74267836b067e09f40cc89a30a85066618e82b9046208ec11e8533112606642a1c54304cd133e18e814d0a02268c13384cf13f6287c4a489e11442368c50344cf86de140418e823b1a7e153426788b68a8715342088ab91212150c00d86a68333097420685fd1a8a45a40cc8958934708ec12e840d0a9a07c41d98d3f071e281a46dc3a50462150431385f90c7e0c748bf802302020f6c06f8b4304cd1f3e5698a4311b630640cc817902f61f3a0ccc98d134e268c0cc89a4983335148608bc491b72c2c56e89970aa24bda1d2cb67029a08ec11e83a504c246740a584db13a625ac47c916500f22a0a1d2cb67029a08ec11e853306023064610814b09b6)) (q (ReplayFast.packedGroup 6 0x4c049818b32820b0bac0824497897e188429e8579268a25fa23ec3950789119e1ac877e88bb162c07687a084931bb4124445ba5aa1bac33d8717206a036222ad33b2229112e3e18ccc82df2b5c0b78ba0884312fc347405789c6015a1eec03525210a861508e9e8103005400e8080876f15140cc42f185e207c2183c8910fb2265a176c583033105f60d780a902f9097657c89dc83ff13f459b41f78aa2484a0e1c467164e2692057c83d1de101ee29c82ec80b3039c0e181ff00b2048c13281cd015e01ec0ff81c3224e0edc8c8805902460db41b481f70cf209720ffc1c3029201640e18121024601ec1b5836d060e44fc1db927103fe00342b989d1072a274a1dbc14b03850c1e02c81c3024601ec1b6836924ca19e46378c77095602bc12ec07b00122d6402c81c30246034c6338bef228208ec43941c380f6069402c80af031104c6132850e80f70994287807a81bf2a4c29c8a9680f7039c0728307232a016418380df00f6048c301882281bf01ec02c8307024204fc06f8007150e016408d8123027e489c5ae879b02b604840a5825d0253001c2df860303e20b94405920880f70164183813f0296048c06f879b244e056c0af8007103e4b1c02d81290d020994069840d07ba25d40e18d250ae601ec0984129860e04fc0a5805902360484091826504ba037c130879b244e057c1db840d0fba1e2c299823b02523ea445743b782be42844bc80a109162a621a1ca8d0a722a22183c19100b109ae41d82ff021a226211fd23b076d089e2b48c19069e0d0a0e6c507153506a644882050a8505ae42d8a6a826331345034101978a4a8c11f40f985ae276a062c207040a3602061c4090183027c22a826a80b3103407c805901ce0404992919501be1cb41b682650a1e039413080c1018608ec1168053224e279c65d862b10de152c5a18e05041635b2061c007264a04d41b682650a1e098469284210e3e030c0b4892f13120494317840f03da031400c845c818b141410582051706372a060c05912ea001c992813504c209741328a0513f2251c4e08a0d0262262409280c10f1614cc1188e4b10de4c2a060c3c71146031406040f9881a01640738101264a465406f836d01f2099428780e504c209744ba8c29025208ec1168053224e0e3c65d862b10de22a44cb85008253099428787e1063217ac11381290842081410383ed1b0104a613280d3189a0e540948231071e00ac1518087039a1a843388497015504a63cf855f17050406072826100b204041d0823b02522aa44f34129820208ec1d0826501ca098407380590252449c206850f0c5605ac41a83190fc2116c5c1416b989a2dbc1ca905113ca414a094c10104760e84132850f01ca039c02c91630352103440a87e10f3e29145b34101881a04048ca82650a1e037c072826104ba039c02c8129155224bc098ca0513f2251c50689e70a9e06c43db412984ca143c02c80d30252349434081f10db215345f9412980b209942878129024a047409f80d3189a0e54006879b026217ac18c84970a3904c61328681076a48141d98abf00361224249849522b61e2c2a48bb90b0205aa094d0ed0cf20c1a080c2650a1e037c130825d01ce01640a79163035204a4098840d102a1fc46148d2502022aa45078a0513f2251c4e087ef13be2824506864d0362431c2e692bf0896282a080c2650a1e034c626847d22ae0c64080851c892f11bc2c9447da6ca01f416986791cea1ec421e900088bb152c423445b9552223c27f84fd06122aea19bc09d04d614b419b43dd876a0ecc008933a820311bc1ca859280b30394130825d04ca01649b28199081a001c0808257848218043c54101858a30fc62184cd0c06004424d8599222a11f202cc10100b2053407280df014e095c1d0887484af0024132850f01a6095c004826501a620ec25d82ff08de218460042ff8b7a251c4cf84fb1339095e5b98ce9092e301202cc14d020201641d082650a1e052c11c825d081a0bfc35d862b10761e2c5c18e2d157e1f847038e330c2a2c3a10dc33916be1e2a080c26510d5016612e81a3034a016408083dd063a095c10d43dd881a01640d181a50202069413280e50e661f7202cc26510d61034072805885ff06940d18c4880b30694132850f0296053417f805909a21e2c04f885107b22c241ee849f157e124c24d852708b617640a681a500362b0c0f682f10d7a1e2a17fc265034609840a5825d034a0e6c2b2839900fa004400980150912122c2468c29222a0f64168850f02960bfc31d862308ba18cc63e8d351076471460688408c67143c44c863320f9179e27c85e690774c4c978883a98a7180c88a407b912201ec2a14c4d9436288450f83fb1425200640091229893040c6144073838201cc0164c3d9fd21ea473b4c35813e0f62616c71f084120d655f878a8843108441a445588aa0f6a5f9c79f0fc217ac5f983ef0abf0fc42af4c298f9247dc3fb46038912180a610c5f908b9307e81683f11c0d078e0f18c1f20b212c482b4c1f895212ac82d4c19a542262a60acd4d228635ea5f9cb830fc12fc60fc8f7094670c642f582ab0715228614e8a331141096634082591212498a32ec4b70cb929163f08a45071d2fb65c18e151c660fac7164b8396ce415c1f6908696cf0fc41f7905096a740cc75a82b32119291652287ba9697) (ReplayFast.packedGroup 6 0xa34258861106ea010421f874a86eb162c0768d4d064e195c11c8cfe86e709dc1d084ef01e6053448082c505860dcc308865d0b860dd232ec23322c90dce5488d8484ef0e84079814d120213bc1628da71aee360c13b8d550cba170c3098d9e84ef0b14480814d1b4e13bc1d08d83087e03cc6bb828d064e19a41508d090d8e013c342873102da09dc1b98d928cbb05d41198d0888bb010421f865c86eb184425880f3029a2404277828d1afe10f44104039807205d422e40f3856e24040798fb11f5a0e841f58faa81e70adc16281d7120203cc30986111f9d03ce15b84ef12020b140eb82c3074203cc7e78fbd02f20fb411c837481e70e8441a83eb047203ca41ac00f047237b2414c6c10541208e27d8a108fe710f43f9828d0c1e11741f88dea9043170c22e80331b0609bc1168d4c903f3044508480f8b16463a3f9c0390066010467f4437886e40aa3eec1b30b9a16323e7c95504cd12de25884b720311f160d88bf68d6b05642298b7f214119a60ba803901da162c1938669022d197632e838c8b6b12ac2da44ef84720e842778901058636ec161890109de3a5c1f68eb08b6b184c21c85b489df13bc1f782c3047213bc1f58db689df0b0c2778239074236ca277c3a1058619bc74a82b71cc61f743e28239058a14f43e78611096214cc0a68d1709de3a341c284d50d6a08b472f46b5837a145c35a928089df0ff427781910c562234729820312a51f7616282c30a7a0adc11c858b001e36b23e2c239058614cc1d087c48f9f08e416187cf0fb30e8473f47cf85860fbc6d845b58b6a46143c442ef85de1fc235cd1290d711d563aa87c3a2361b2485447b7871e0e2c15987ba8f1f125431781f48d67012c359451f85c20ca428f86288ea71d4c3c747b1813603241ec47a180fa0e6c1cc8e2b002a12348aa47999d2a0abc80b46898d120fa41f083e520a247cc716474b81da162c5aa47418d120fa41f087411e1208e470a4277856603b42c582768e831a241f491f30742372a344c6891c460fc483a4689a3e6411c1f590748b8b1a8c3b4412d825a17122d0c4ad25490966067825886830dac1a043358c7e0cd209dc1ab027505860b0886283e70e1c52141c1820e22aa0b2c1c103e503ee07d8164866b168419a43f98e9618aa1e4c0bd02aa0f240be86890e261cac1fc86350ee11cce3a085e28e2f19343248b1a8ddb129c50189d9069e254a263c4c703311b1605489ac8d7b2fc4784453d8a7a3a6435e8eb907d63aca35ec6bd047a36f235ec53d0d8a3a6229ed2890a7a4684691453d8a7a473475c453d9d6e0e8472691f31b7a1af4254853c8d7b0fa435e8ea08db3011498a46c587da3aca35ec0f51d4d1ace03390d28d1f012c86942918522075a331d0891c6a05dc75b413982720bda321c6431306401a321c6431ffa10cc7f44643a13210bc7f341ab8296190c1b48059035600240ee8189029247cc0ab463980b2099a24bc4c5092e1f3a319c0590821187e414882a8bbb28e40ef8a64820b167408245d982ce10a22c9c07313b2274c23683950b7e460c82a9141073601f494483992342004400a8489091a0ee48aa90651e46420c2a18d9a85e318ec42182f08b1b193c18a86628b0317dc903457980b204fc4f44573887e1b122b4c50f22de055a2b2c3f70821075e2b28fd703ae3efc1f58fd083af075c8f98df283af075c8d08d5e83af15947eb83e91f9203d40eb8fc48acb47342b241d783ae3b7c2a192891fa915962b2823d1be5015e5cc801b00ad15967df83ed1fa1157e04b8b988a9b12bc1048bdb077e187a2a1c4af0a7b082494f4225877e1772111c04921a5075e11d8fd7047214f2012c1bf03b2075c1118025044914f60078df28987130c271850c8a5b027c8d444a7894e0d541a989ce894f24fc1a8894488574a0419386b30dbe0d6a1bacdf10b8636ea1aed0f90c890bf62c6877e85cb113485282fc83db055c13341a58b320b044074189845e10aa094c1a50311044e32785e2821f224c05740f180ba07ec1ee407381e218ac0b6807301e204a4132840b06ba4d948859297093e06340d181910162001c22c862922c248242c2823915460b948df8113031e08dc78d803f055e07543508685021d044e9a288fd073a16e415d832903da0bf2087c237031e3c6c157803f237e4d1431c8113021e03b40778fb708763f2a1aec25f02510b960789202825301cc094819085bf0e641cd84891395096612c8bfa825304a4206800701e201cc303816d23e60b7c2d282e522164a5c0589161031a18a428493450346116420483b1252a0ca45eb84a70b7213340a78a150602063c11b8f1b055e00fc0ea80b50d421a7c34286df10420d74542922b11ed0b9607891be85bf03c431542db8c5618a430184cd0651063e9a48a711d260f947474129882201cc8b540f180e608f40c8407380e603c429190a105b503c603982df237e18a49048a810bee42840c7407380e608f40399195015a0134091814b07024a5c8df862b0c5248249a285fb17920b9433c887880e701cc31591910f1501ce0c7815902b642748a581230296001c2a28059024205241ba84110a5a01cc2048bfb01e22efc094452d8a8a016420885470a82063c0d28007167614b41d884030e960ca43f9452d800e1e62283c899020113462c18236893f447c428818a85d7))) (q (q (ReplayFast.packedGroup 6 0xd7226ec0090af50416004810489b3002444344c380121f5225bc00912f112c6004881c890f00244f44481801220da1cec00907390a16004828488c70024567445d8012166a22dc009150110ae00487f487a300242ca4389801218c21c3c00910ed0e16004846286e700243fb436f8012222a1b6c0090a4d0dae004882c86d3002440a436580121fea1afc0090f350d6e00491a8865b00243de432780121f92176c0090fe101be004806e80e3002403842d180122982053c009014d0b3e004835e858b002496342c38012491215bc00926890a8600493408517002465d42818012137a13bc0090b39040e004810284eb0024196406580120192137c0090f0d09b60048644835b00240d6423384aa4bf2115c0090f95087e00487e282cb31740b2421980121f22109c0090bf2137a0f9c2c12159017621d805c83db06cc2a780bd08b61dfa0f3c88f0f8e27e20a0c00902824aca0f1c5b70b720b820dec0090ef906e61fe8abe8357002402c91a682ef4a6429441718b2e310a001c327052e12d430a851706b61b6c36f86af0d3e087c00181d482df0abc01f86dc8253002486240ed85a2020c1674089810646d2025c0511cfe012c9448e868097022471f80511cfe01640258e8909e603b468a89a302de36c497783e90d323a0c32a80f502523a042b58565075505be74280891c7e03b468a803509e6268c0258e8900a239fc5ea86990caa465c24583e51d0603d4889873d1d0104a60768d15011238fc0288e7f01ea153474040ed80a2468473f408980a21f6202ec4390a7901460258e8907d63a12025d1cd047a36c473f83ed1d0900e6151828f054a38ea006c4ff0b19002600683a1025200241cd800c801305c40b7803902de05c400680550096014401781ab0ad605dc00680090372160c5d88ce916ee2f8c67884bb00ba1d2434c869b0cb24ddc1df8cb701ea33241c380890ca603b40778c59250e33620b7c533001a004c1b5836f0732122c115816e835705dc00481fd03f62dca0b7c00d00a20902094d3650019022e2578d268073160c604400d8072003404582ed047a2e441f68c6a8117022c180816f01a604a40a4830106da0da40d582cb0cf106ae180836d06d219e41b5836d03560b4a0b7c17701160c04140836d06d201644c74129801207741b7836903d903e602c8f1c811708ec01cc177001a04a401c808b04722d1a045c00d19d20fbc0454039825205dc006836b06de00e40b7808a80730db41b48b7b01f200e419140f9845a08e40de822d0472227c1f78c8918823164193800906d60db410080f8837b00241b5836d172a2e345c58b9105ae0c9c10089da82df028c0b7824083571664040828a811708640d5808a825305dc0068009025209b40f18b630116010c0de41e38c7e1894004836b06da0dbc11c822d172a2e345d88bb51716184419389f6837b06ac5ca8bad171a2ec45da82410562135c2c5821309ba1992094c00d06d60dbc051812902df4a640b74129814605dc006863f0c4a00241b5836d06d206f41f78ce91912053463982010cf2219c0918128837b00340bb83ef0146090431f862500120dac1b48ce919e22ddc64483c10406219c094897318b2079c66a889e82ef0dbc1b4805924d905c602c8a668263194442641178106450208ac38901de1202079cde51ed1020e3378039847203cc08a858b010613bc13b803301da06f40a68901058a0a341d081e3007204c40ba817120ae07cc33481171f3e19fc32a817720820e1402f84d50756120434b83f707a2180482441f3920200e4277811507421eaa0bbc4ef010605d408a8277006603cc07681bd12020a34334880f022e3e7c16a8683169e2ab48248f73070e022402e865a82e304c40ba80ed087e1f6c334879f078221ec5a78fa28263162c01980ed1c66385c21f83c10b6a1f6c1cb817702e21bc430691d7105100e604181150c22240416283a103c603cc0a684ef05860a3409881f30a5600e20f9c6110b16385422e83eb0bfa170a098c083022a184448082c50742078c079858b04ee13bc146822d026205dc6f4826f087a384a0bbc3c108b904c63088175007210ac2e1843d1f35045648082c5022a08e41d08e3720b60fb4845411584720e84162811507d60fc470c4115a0aa0fbc71840838742020c1628901206e406c1f59030810704c4277814d01060e84480811507de0adc25b80a30fe64052098c3a109de020c08a83ef02ee405208ac3a10106240484b90188107240404182391c11020e13a83a1046605b4079858b09de09dc01980ed058a0b0c146811509861b0435f82d5074200cc07681bd03e604c404141158cfe1d8408a87910b1d07ce70086191c05020e02780b31826020c04b934703e6205c3294275874203cc277814d05420fac61285ec84670e84119851704ea0a8611c8e0084eb12c4079858b09de09dc0de838307d61cc42ff867f07821a5c26989d7205908ce079858b09de09dc019828d060208cc21f85ff231e0ef41b283e104ea30cc6408b4f18fd08ce1d08e0104663e5213ac4b10b1600cc0de8383087e170c39885ff231e182c304867f0d061a141e085370d82121c3b282a10ba249d478a85e909b21dac36486d504e909de13b8373029a0e846b6837587d635ca1b9c277074213bc079814d058a0dcc1ba8d8507de08e468543758742) (ReplayFast.packedGroup 6 0xeec0378ce0837710cc0af8cd301fe0dca0dac1b5087210bc1158c96836b062c0c6817b17364d745cf82b114760eec1de8baf00de2d120c5c18b031b31ec1f68b96831711dc30984750e6e1a8c0c58b8507da2fd20c5c2b103921d445cd41898d461cda091cc37192631ec091875a82ef05dc5a6820b180d05de103820516e9057e21c843f17b905761dd83a682430484679815d047a2eda0aec15f02ba329a0afc3ed19cd057609091cd19e5056e1fe809f06d10566200835a82471c2c1e941218242303c0918239176d048e0908c0f07de0e84653412182460484653413988f611e402f83bd0751048e09191f3176d048e091928919dd048e091847b17b61a6432a83ab07d232f407a8cce8247048c5be4133813613ba091c1212342329a090c3eb19cd03ae31d833505f502c635c8780815b40cc7738fa2811b1d0486e406f8afe039c25e928508221004277911104260872016c06f024601cc037808d00b2057c090802d081602b409c80eb07024c9405881ab1872068c03382e50c820622075c059060205340cc831d063e143c2df86bb01d61e7c11c885301bd02b6016840b00b2057c090806f00e6056c056818b2656130c2df86bb06061e2c0cc8554815b056c016840b00b2057c046806f000e02c405681590266063498b815d02ee2b520adc02d02be0234037800703220e040588159074a458498b814d00ea06f20acd1030926440c3d6845a805b0164208825f005904e60378190824747cc0c8402d80de00b40c840eba38a04e2016c15f00de127c02c8411024201cc8f981bb02ba098c01685bf0d760a8411e8236805b47cc0dd815b02b2016400380b1005a06d4033814d00ee1044131815d0146057c037849f024201cc0b6828d04460b54317844d0b8e175c1e582c504722a8c168915710f2024c0c78237024631140e988d901d61a7c06b86d30cee0c5c393844313e20d1c51342d18126225411b42c589ba2cf42704223a3e606ec0ac8059036a0534208815d00de08e42be8222836b47cc0dd815b02b2016400380b1005a1044131815d034206d40af806f093e0484046807300ea0b1435584b0858b16fc35d84d105432b1c53b8a6d068e2a5a0ddc1b500b210441ad80a70e5a0bb40ab41b580de4c5a090c2c508ba101c208855d0241057e0379374827306ec5834123831e3c6c43c82a90a5904869648c83084900c62ef90df0061023604681a3080a0da2046c06f031a01cc0ae815f011a0ecc89a82a0811b01bc0d0807302ba057c1c38069029e06e4340840b08060234245849b17d600441cd819900de01643c58a1502422a540c4408d80e605740af83870762100c205806f034201a40a781b90d02001c04682e10a920dac13b880502430b14008839b00de1aec180807300b203b43eb82370242096c1cf81db0696136c2354121892e22c456380b50237119c549408d8806102c037807302ba057c1c3806900220e6c16281b90d0201642469133070a1b940da85bf0a1e1aec41d8189020101be02c8007024605240a58121232a01bc22c808d0d02055c340815d030e01cc0dc841108060ec423181390f16065c302408d829601bc1c08121000e11640af815d030e068c8ca8149027e048c0398075011a222408d408d827e01bc0af80590292052c1c08121000e11640d1807509864474228808c823716fc3c58555023645d41c5810118a20e3a08dc5bf238a22c4353406f8ada048408d835f0196016400380c9232a052c0a4813f0822055c2ab806f07a20b422b6c059000e046c090835f0f62032c06491950296052409f841102ae01bc168c2d10ad911ae05a80df15261774235434b93a6288c1a589ee8a5b00fc61d44f183664c9a0bbcbfb02ed125e53b8af115d22bac560896515550fee317886f045220c2177ca5114960bbc5278a55092e0fec1318a52892f01644758a55149629442e58a49138a00360d9800c873f29545258a5309f2016447589c50a1e01e434493070eba19ec06b838103322d2a177c2ef0816294a177c2ef14924674525805911d60bbc52489c500f215ac2878a5509f20e041cf807314ae16fc721814d1b490e7e525805911d6271403c8959029a35d40a58d1f02f23672177c05911d6292c52a8467062a2712175ca93182e2ca2139c007092d088e16782ca84374824278851e83772b7448d922b161903ce2c1841104620e0413e409381e608ec0a6823d25fe0bac08a83ed012609ca08ac579105503ce0a682ef04720e7c4f382ef073e08e402480e7035643440a480f3091613345f682010f160f6c1ec84531caa102c41d40f385de088c02d814901ce012498a81ab0a5a0e7c11c81db051a08b408a8bed040203cc55c41158322086a079c4ad01e6377c6ed83bb1d9103ce02083ef01e63cfc7be81bb010e10d408a452d85de0e7c11c852d04022fb2296cf731bb20fc47b742ef829a0bbc29691a10af3187c35e452d85de05348d0882a85df053429680e1008a08bc1c981ab21a24acc0af82ef223e24241c0808c812715ec0fc82071bc50246048809306b514b62bc852d0af60fbc79582011d9515ee6e582011b7d15e63c683ef04e514b60fc82071bc60fbc7c242ef85d621e478d83eb07be206a004c00905dd147e004851e8a5300243ca44978012125a293c0090af113be004852c89bf0024349435d8012)) (q (ReplayFast.packedGroup 6 0xfb40d581bb039e056c09e8bdd00ae0484658812319c201bc1f78ce4824306ec03283fd00d24c148cc832d056e4d842fc85ba80af073c5ee81ab0376056c09e806516e206d4601812102e2334c9a7871b0e3a1bf437a81390f120fbc6588ce100ae3392090cb71039e2f740d581bb02b631b41398ce107821e240908b3f19621de4611427380ca2dc40da8c03099a056c1c98568836b06d40dd815b0d32195409c81b9196106d60da866f19c106d60e78bdd027a06d464241ab82b60d1c21d843519a60cd4658827319c20eec1d387030d46073c1c9813d0356300c0da8bca835708ec0d5427382b6019409e84dd04e60fbc150434b80ca0b446598c22868f073c0ad813d07da2f7219ac07103750cae2bf827308410b8621a934e858b0eec67542a1839e056c5f2843b19c9073e0e781bb82b604f41f181ba839f073c0d54281805a43b20e7c0650ebe01940e783ff0501073e29184c5039e1122140c52300ca13140ad8393081610349b88199000e188415b82e1108603ca0d5c15b027a0fbc15041a5834a07ca0adc0ff027a326c1408c9f058a326c032815b03550c5e27291748503326c09e828103550b161f38c928503326c09e80650b06452463d817b00e60bfa13ac431269d0726140850c836b0abc5e041ab87e2328a0c6c9eb26be073c1ff82b682bf0e9c06e8b74827b019409e8b8102be46445cd418b89c62e1c032415f82be0cd20c4c59101ee107a0c3c5832291057e0af8065027a2e045d5842d0ebe2e9a0afc065027a2e043af8065098a04f45c0847902be2e8c29181870c42073c00383ff0fd60adc136835d156a429c9af84ed058e2e3c5c482d71725061e03284c50b064a120afc3df1755056e2918273093904f60328bab027a2ebc26e827317660fac0af413d975604f45cf80ff173610ec091413d9756019409e843108762e9c5cd8597228e42c209ec15b168a2eac032813d02bf4d945cd413d878204f20adcbab00ca49dc5cd83df1746056c44b413d88f62bec1ef83fd1745048e1dd81218316313a07fd36500cb11ec09082c500ca048c07f8b8107424a248d08b85175e2d149ac86990caa0eac16f8b9e824747cc03240ffa32a0192072c0b3027a0b0a06ec47b08f23e62032c2c502460484072806501ba057c5cd8ca3193610f42178bcf192e08e45fa80ff0d324d6a07fc65501fe0f9464940ff81fe1ee40dc832b191e0b4460e415f81ba01941628123024210e46728bab0472300c0af86990caa04e41f081ab1961057e8978c8481bb039409180dd068e057c11c8187031a0fac1b48123024211dc3dc816d1916184c158847503121d420c6c0dd00ca0d1c11c8187024232141588a3b077a06320afc0dd00ca04840af834b031b063409181b507d606e41b441b5824633941f081ab8372330a0c6c12319620fac65c41878246300c1f58c0a82bf048c08fc38717b9037607282c50246048423b8b9b1946326c30783e51926025c06e86990e6a11d40b687b901662f3c027831681bb0b145cd81210246328c64d83e51926025c30780e508ee047c23a816d0f7202cc5e780dd009e1d9c2e28bf4823f04840918ca3058a2e6c03287370d4608e41c240dd824219540918ca319360f94649860f00ca11ec23b8bcf01ba323c1fe8b1d09222c7a06ec47b08f2017c1d583af193e134c2418791056a275c5fa406581ca001c1628123024211dc08f8b9b1946326c5b0860f02be0f946498097112e117c647816d00ca11d45e787350e6e195435182d10ed2307429f8bf480cb11dc0b6818708ea019439a86fb0e3202549aa80dd192d057e08f8b611936048421e8149179d047e090811f087207240af411f868e03940038123024206346728b7103562f7411c8c0307c2330c04b87b9030e18ac64282750c220ac408f8a968357048c67280e5024211dc1f08cc3012e117c44b816d1962306c61182d10e061bfc343871d0e62107462a842719a506361a3812306d60fac5bc812302420fac072818d19d6306c615804508ee4dac65c82d10dfe1c7420e8cdb07be332c0d586b508bd0636090804107d6048c0c68cb9029a31d415681b519b601c41b4438787d62f921b5c12307d62f940a48b7886d30f7c66541bd8472301a072c36901ca0b140de4369858a0dac1b44385a6b62fd21b5c2c502420dac1c2843901ca2eaa1c2c03702420f841f58cc3037232c41de813921c60e321b5c2c5024603945d9436981ca2e6a1a5c3bd0272438c2b94347858a048c19acbb307d62eaa111cb7107d62de204ac097012a088a18bc76917e90c0e01b8041169104ee071813a85cb039c29f42d188f611e487942c585ca0b4416283ef19350b961d082d102420b1423d919518062f743b483e90d32330c32a80f5251246846588ce107562dc2168c3f1058b048c1628ca302460e641cd807d091a00548aa8cda80e30ff41da85cf00e10b1609182a187da3392111cc3707a6324a10ecc9f077e2d820e9c14916c107260a48b70837b039c5a241bb87da330a0dad3550b121c643b085a6824708ec091418d87760e340c5d0e3074d048e02c823d024206d48e6823103162fd45cd803b0245062e0dd8439031606340bd83df174506ee5d583e3198506d611e8121239a160c208819907fa10041ff81b51756300c6428793193632c40e486990caa04e45b881bb1476) (ReplayFast.packedGroup 6 0x7d400e82ce80df100c1d94065848602941b3400180021cca02fc0010e7d015e2db85b9075900f62e681b317f900de78d818f055e08da005c2091a250006000818b001500060008cb10002002c0378cb900ae464c1f58c8e8017000402b8065001600dc9258c8e806f00040058037007a052c5e9403d827200040058bf9196a0254658843b0da20abc63f40378002002c65880010016319465a8095078204e45fc803717a610ec5f4403780ca1d7c000800b196a02541e0813917f20824656842d136d002e02f8071007a025403b813908f6002c6708c7119ae05dc21683df198e0ff4509400b8166017c038809500ae11ec1e0820901c6002c66183e1047a3392005c209078200dc23b847901ba10b43c486f10df21c64335800b0835038e1fe8a048167017c0388095027211e46038bff18060f042168b0680e300f404a813900ca11e407f8c9f17ea318464d820900e2325c2ed8681084e307409b8c4b05ae278a038c0ff193e025409c8bf5041212bc01e8c6100e203fc01e8c6102722fd405982a318f502ce03280ff179e015c0268c9f012a04e45fa8c310d321c640c4812080e30aa4077843124d100f604a8139007a03fc64f8bf50296326c5e7805f192e09d439086a30221017e03285970bb601c4211801d020e46c440c83b8807b00f4670805707d60f7c675855f198d00f60a580950782017c059812317ba10b401e40b3812a0f0409c8bd917fe334c104843b136d017e02b806508f611e42ed8afd002a008c206805e812b0254059814d01c502ce000805701662d6c08f8c648167025405980e380022d945b8805704460f7c2af8b68816700040ae80b302922f4a059c1590272000404a815d17f2081c02b8091033e0aa434c871905c232b4059843b196102ce09c800117f2015c0718045012a05642568065016605b462380e90bb5057608f805682b3000402b8cb5023e2dd204ac13900ca056493b8bf5012a05240a6870d179e3184351819f193d056602b806524962d82091c43522a21e2204bc097112d025602b80e3012a048a08fc0e30db1044661882af18f500f6032847708f21e2437886a50e32106c0c480e9178620e416a82e9022100168f485748003001408f806f00020ef4111805700ca01140718091007a02ca000c00101fe324c08f806f02be328a08fc00500ae047c11e80ff02e1047e00080ff023e057c6494001800200140ac815d034a0eec1de8b74834b03fc10e415d80b2019402b8edd007a2f7c1b9415980ae0194000800501fe038c22f803d02ba05640b8c2c51945056602b80e308be1ad40ac929c82bb000407f815d00ae326c071845f02da08e41178bf5186e31ec00184271895057602b806501c6117c01e811f800a0eec08f4001800a03fc000805700ca325c1dd83bd19ae2db403780e319b60f8465f803d08bd037665f83e100ae08f466d4005800203fc0028c9700ae08f466d83eb19a5001607f8057000a05745b080dd0e061a8c11c8bf517b619bc64f415f87ca326a0aec05702b7038c09ec0910247011402fc02d01650016032805700be011407180910166001401ec07309b9001601e805f00ae001409c8c07136e056c21d8ce080bf00f409e828d0246017c0af87030d46057202fc06500be4a2c091806f08ee442c505412380ca017c945847b08ee048c5c3850f0426102c57f4123827a0a3401e806502be1c0c351812318e205c43a88c0682bb015c3d181bc827b017c03285970b81048e02b823902ed00f602f80650b2e048c01e85c08247057432a874709e6017c03285970746015c02280e3000a001c09e403d807a0a340ae87030d4601940d28123169a0b1c6178b5a834b0a340ae87030d4630c401e80570146300c1f5935d181500f60ae86550de21c0c33584ad00ca05c416481a50606048c1cb81ab007a2f1a0d5c15d0e0619ac247843b18d9048e5a4812308762dc20d2c057009e06fc0ae86550e8e13cc02f80650b2e0e8c0718005027b16842b58411251601cc1d687ff016504e611c805680bf017c03284bf098a33ac08fc3eb19c1017e03284c50916165c02b805f023e332c88984010431047e1ef8ce480bf0f841f58cc302ba1c0c3358065099a131424580572206444c60184530802010c1ad8bd10445001660d80928003015c032924b000a000402f8bce8003047c002805708f64d3c390871b0d0e1bf41688c1d027a000464f80e307562d82000c2d1183a11ec23c813d193e0eac26a8b61075e053429f800118c20aa45fa411f800a017c08f84311935017e002813903121c6c37e81d300ca11ec23c805f24e60ebc64f84d3170d04e602b804d00ca0486625802d03e504460888bbc823f015c032924b179d0016002842d086a104c08f81890e361bf409c411f97ba015c032847b08ee11e40268c55038a03f45df81a5248203245904005800a1bc432a8719269e04e2002c06508ee11e4090934f0312106c20c800508fe161c1cb83bb077a047c5a48b5716ea0b0454d411f82922f84037811e82431c6c37e81210273057416880650272056c65981491779056e0a48be082730b4409c8b51027a2dd41dd815e827b32cc03241218e361bf4168813900ca048c0908b7519662d42090c1230e361bf416880570242306c613412185a2015c60d806f18560fac1a5406f8656019202bc13d02b6)))) (q (q (q (ReplayFast.packedGroup 6 0x5f43468a0d0e460e54220413995ca0d4c4cf4119862a2842034c02d00b204e2030c0611e5e0b947c4866f211a05348068201029214f402490d300d241c411c8e37206e05d408c83bb0742416a08cc2390322251a030c0610d1e0462081c1ad0206176208cd05b0292053429e900d11b6070c08c9085039219bc84683bb20e24a5424a86d7080a08620e4d05b0fbe26fa0e1c14d201a081c0e140618292019c7c4806920e205348d0900d11b607e429e81c71002416c62281190d324214352806105aa0b5c0eb82d321f5070e337908c837f12d46a341a5964e070a093c0070c7903f607e802d024d068e239850a831b145c2594163862a13ec3bb837f0c6e4da20a9c02d017f00145b7894908e6288a002c05902c611a42378a1d0aa602fc0b1846f0a1e20ec54a8004817f058c2378469143a063446f8a0713f6287c05481291076286c23385cb048a0c2c18889d30e7227bc0a983450a4a2a3c37586e30c6a068c36a80bf065d06362a98a1c82c7251c094894908c225343da81c9127e16b40e981bf0bf2063427b8c2102c606941b98be700860e2a0c6c1bf0372442c0c6929307150636301818c83932524230894d037e17e43da919d03a63db42db85b9184207240dc910b12024d7c1e685230632158c3f5851c83a7023488541bfa6ca473424841ab902225041a989dc83471ca433d8443033a0b620ccc1ff163505ce23990d706a62a2a096c505025905062028410825b341453e8d9e825720640fa411b84c621ac1c0410583e620c2080c54510d5038607081408013068400440c186da0302037c4990355010e273806e806b010c01a40eb837e0b6a061c1a3018503a63e9853081cb11a41e4402581060092056c27905ed003e074800f040e0392046c14d070202b43a68149029a03ac97f808d0a6a02d42c187bf00b22a0c47c811b14ed03ae97f8059010205240a6808d01d612342a384c922aa1aec29a82d314ee212c07340eb815a19e48da92ff00b2001c0a18149029a023429a866f01e608f42c1826704a608cc44c80eb11720402073c059139e23544e8859313b206cc32586ed127e0df42398854815b02340a6814925e902360568067098a039c04640fb81f63abc74a842d1d5503ee991843b18bd039e3108067064e001c97f83b7101502b6073814d01e502362df878f0b75003e4138f2c800b096c131800502560e048ce812d263605cc0e3823b228208b4046810501f6003c05690331d6a05d44a1400f87de003c80b82991d290416142833f0e9e499c0824173800a04ac096931b04c60e048ce88a121f605cc8e6824103321a240e98f2a833304a4050910b26ca01f48e5908282e706640b981d307de1e620e9d033055e3ad20b9c1991e120fbc795412d87024674703812d029636e2096c2b305320abc71a8def1b9649e400a8c3e8257467402c88d5127e02a44e9846f1c59001602c80a304c646740958129070202cc12d8239047a08bc09688d5127e27544dd81af0c9a154405d8004825b01645ef88a124f20a0c1438b53067e126c8818688825704b402c8c13187246741318bdf070202cc263825b047207bc6a4812b0d1205cc2df852b01bd04b602c8c13187246741c0825b047208f40f7910b1a920514161868922060dbc54e8622825734fc4509279042904a61098a3103a60164016826311c6254451681af0c92467405a8355144216fc2d8810d094614f409589f51456096c19e816907022a548568129025a101c222421383a608748ce8212843b074c039895104c2238c0d782630dee096c4e380bb01b219d43458381144221ac237910b02fa05545154213816a01cc4a8810d1441074e10981d300e625445078a2108de0e5480a91cd26ca18aa109c1d300e625445078a01068a27d42fd92030c4e4d9451080590dee08f489e41d3842600b40e94213842600b44a8421384be084c518826502da1bdc50083530c96238c6e789c6842728042058a1704ca238c0b686f70a8a097c4e38ced0ce61c4c690910b145507ce2eb83fa83a728c44a88059145a280436188e2838726cc0e189aa839f4a6c91e92cb0bae08a20e2c64d1775019603292da8123038404892b280a30aa41518050837b02d4572834f133d06ee23887a4836b06c40d988bc8357122424981eb05f1005e00b8221048106962cb87ec833f039c040418b8aba15642ad8883249106266b383eb07da35ac11e8cfa82ef012c7d282a905263b4a0b8c4570169057e310826c82bb15c487e8aee82b316fc8c1853c804b07a401241398102011a09bcc3d0f5222da091c6891d69010602185d4807f010401f902282431a24843411f855e0ac429e411185560a4207ac98f061a238c48b83091209002e005823b1cf604446d783f11ced002e0058e6f1cee04441f68dae801704446d78e3d239a39ec1f48e7301ea39c4005856b0b0a39e48d0854d1a25002e8e68e7b1c7a04446d7800b07d239cc07a8e7125de1a6432a92891cf2468468985190756034c2b2400b8016161408f400b9cf24684005411f8982459c9378902822347cc7378e77047a0fac73d410783be1e0431b82e681ff4c948ca815681df02a427840e99eba402a072c2011d99038e32784f0809b013429340dd91a224ec2508934816701340724035806a4b4204ac05911a901c66b68d7f02f2345a00ec2f509da) (ReplayFast.packedGroup 6 0x4164cf8081160503ce01681b306e202fc1bf86eb0cf626840548ced04be2932077c5cb079d03a625784a91df903460168232814b00b44ce80d1014a2b8a068c38101a20c84571802d014a2672068c0d1005a2672068ca8901a20d24566890106aa480c58c40d1951202ec086814b009502ce02c80b28033016400c80c18b06046c13340198462094c12a8019003b016487540198b062404003868117f6007494283331eda0b343978277229a00640f586f2803b240424484c5059a00741798ed4803b12dc0d6833f003a0302065c90100b203ca045c08b23e6370a045d1cd1dfa0fc477c406380b200b4059404980c6012480b83eb2059018e031903280cf06cc0e84063847a40b4024901707da381a024c049239a40ca024d1f3183d011612f91a10816160c132804500c6034453181330f15011620591a10b06019c022804904ad019e1ad840b23421b5c0a1802d070209940038583090e022c3c580bf02660f641eb88a30916126c9a5806717da024c09481530aa6177c2dd906a815b4364100869f090a1d4a052d25f00b2247c054837102da02b41a783450a262a2456681051552029427840ada4be016448f80a923ba029605e8b0101aa016448f925f162e06c41b883150c722fdc3758691014a066c07740a5819e016448f80a903620dc40b98b19017611bc900817d259a2a240858acd195608844b785fb020a05fc8b88ad5068206843978da90c4a20e40a74081815229ba004c009066e06b2012c5f10cd900160408aa90d5604d412180a50602001415e81d922da07a401288450476031c07440059552020438783010d560d7c0a8810b005a0164056812911ba27e44a38a070c9e032c0e789ed000a2a82065c94713f221c40dd8a10815b020455486ab024a1c3c180835f005a02fc2878243014a34940f48167185902060fa80bf00b22aa418090db0c8202b4040804901961f3a056caa9011a0c0409a802d22da09a486d86410f5e02b431780bf0a1e090c052813d154a086a09ec54b107e09ca07fc26113d902fe132828304922aa409a89890b060c04016840b027a02a405f86ab01fe04748ca804d0f1604b4300818b07a22144337833f17da082c09489ed02a620ba09ec947062a267a05fc265049201dc57786750d1602a418091a1081604f409a823501024344016858306e605243c5860107ae0cfc14280bf08de0c5458642859c5236dc62b8e13086a2b2a141caa9026a26241328301121a00b44c580a904ea020411a813d23420524016898b15ba0dcc23787f884eb0994486802d131602a42058adb046629bc33a868b026a160c355810b023a46540268add01fe1e2c237818b02fa05441e84273928e27b4508844b13f109be34083b909d6436a130ca110896251a124c8dd062a2482119c1af0366262a114c86d248e0f044124177895e20ca01cc1770072002c15782991da106fe25c81be844710dc02542018c22080210cd30b12de21c210ac3d507ae122c3d341d195b215c20e2c755038906a627c84fd0251064e0d4864280ab015407e419185f620349048bea81a70de4373876f032502ae78c8f2707d23722043c05913ce160c0c8855500b2279c2c1841107fa0fdc11d82310116021c49781531bf63fc48018f931dd2359c1d5870103a1022e04689e6810f279c7f4823b125e054a01dc23d1bee08ec771803b04623e44043808d1ac6086404586990d421954338866f1fd6087405580d3042908767ec817b1fd1022e045866f1fd508666b1823b224a0c5c52042158b0610442aa83f707fa0eac7f141d5806a0752109c5cd0227044c52f8bf6840312d434e4137826e002a0ffc1b30362233a01fc03f1c810366904826e801b173400640bb965207fc10080d916560bac2df825b005a269c1008a9306aa07fc06a831301760c7c7f040bb85de00b44d3820115260d5405d80d5156e0cc40ef8ad102d20bb47b540d9817607fc1c08901221502ee0ff82011526035402c892b005a269c0d78b2502aa2ca41898381015211a412d831f05de2adc05d81df0b9a03643e686770cea1b3434582e3053205f2100d19d03ff2bb45948b0b005a269c06a83150f8a1bac33d8059125601e457741f9815205ca0fac08d05ca306c30e41f380b2243a0ebc62d0c6a15d20afd0f902bd074e295838b0f7610fc21e88250716201c3dd41c985d22ea20e1c5df077e342a0acc60702b1064688884e501e505fe1108908820304044018d5c82030ef41e08fc2808f00b402340d581aa00b44a740d5832227cc51281290b96287c0b6810113fe3dfc0bf830106223c5c4ea80d514521194392810b0d56283428787b32342158206ac101025227fc0c889f300b2238450f81c3145e11c406a82490f09070e080817f1e2e0c040038f6d1016442a0bfc129020227fc327816d03223dfc4f98a250b96287c02c88e1035e0dec8fe83cf0dd628bc2d286e11eda05fc5144191944a04a42e58a1f00b223840d7819113aa16b408089ff069e0c441e74191832228bc51281290b96287c08089ff23fa0d4c1808f170b6604d441880ad145218ec2768169094906468ce89ff0bf6289409485cb00b223840d781051e2e2ff42d2862682eb08844374101820246744ea4101851a04a450f85ad021a040451785bf06aa11c48184101943e0e0402c88e10202442c0a98a2902aa)) (q (ReplayFast.packedGroup 6 0x46540268057029219bc56280b3003a456c2cf862680870ee402181410c06136407340578cde015c0a1919d00ea001431c407584c602fa02bc057092612240a1804d027e04740929195029200b48ce80750d0221fc093407589262b142c186330192158c0d6840901860c0c276807480af065c0269195029200b402b80cb071e1f84114817b158a1314183838b0c260fe44d540cba33a015c0a1804d232a00b434080cb139a0b048b68127848a14748fd80f480af065c09f811d024a46540a4802d233a07fc02b868103d60eca02bc583071e08a431980c9034a015c0c383070a01015e09385b700ae0b9c20441a5a4820bac0d284b70c4e015c20441ff809a46540a48ac5009a46540dc878a832f013409f811d024a46540a484250bb6456c24a848d0a1a07fc7b68197158a0bdc229878a83ff109c08e81ff0fce050c1c08aa8828701340a1418184be07ba022c14d0089041e33b86730d9a446c08340d3813614a2040c0b5005a259c0408a7b14e613e411840818102102c53a408185aa00b44b381af14e608dc53f857d015211cc04086730cea1cac3458711042e06045348a77072a0fd41e3833d01a6479a11bc0d90b060b54016896714e629dc0548395081629d48fd80bd26ca113c2488a78846329cc16a80a914ee08c48fd92890f4108c611b8a7b05aa06bc051823114fe14e453983c3139d08c611b80a305aa08c406b86730cf61cac3ae826c84630b541188a7284db29ec53980b509f215c40eb8533221629e42348771078e143c344423785aa06bc05180d914fe102c53a8a6f0ce619d4389872b0d16085c2888a6904be21f41e38576846301e44e7422b8c6e0e42018c2070061089e3cb8064810306bc0404025869a009210dc901061d07fe320837280c301846d341978b06065a08dc6210b01039e1468990806312ac01840cf80920f0408240198476006200ec11b0b060074480851b239a08ec11e808702a60a9c073401d803a02342c1850f120208ec31c88470ace0d948e68567019e08ac0168193110107ae2c18639031f08c448440d382120dca059c6bb02920c1a045c1eb0c71006600c80ca80cb022c77840518616034a020c04100a23ba41528ef880a30abc1548fda80833a4c7238051001500de315910b0c5217dc01b80a1220601042668240808348243159297056e180c18840378c564d949018073006e08dc3c5822701660e0201bc073031e08dc3c582390cde036401b896902f22264090403f8b7219bc06c890100e6442c171803f00821e741368c5d0a12019418d825b03dd019631c8bfb0c65010611780d9233a18e44848632807f01cc17185b70b72019402b8c99252e086a01ac041006a00fa02cc0d101dd002602c8008820701640ff4007800e040a0a0c0590281078e00381e2836b01640da40dd80b2037210dc0070435015e0038056843f001c10f4311800e147a187c00710150c3602c84868193001c0644303800e120217dc05910110be602c87b881eb016407a42f7800e0e2217ac0590f810bce02c88c085e3016436542ed80b24342175c0070a410b9e003935e85cb016422242e380b2304a170c007081d0b6e003832885b3016447c42d780b223fa16ac05911e90b4602c88f2859f016446b42c980b222ea163c059120d0b1602c88e6857b016447842b380b2249a158c05912490aae02c891a85430164486429f80b2248a14dc05911b90a6602c88e885270164498429180b22322143c05912590a1602c89288507016448a427d80b223ea13bc059119909d602c892084e70164477426780b22392132c0591275098602c88c284af0164467425580b222fa124c059118908d602c89048467016449b420180b224e20fac05911d9076602c8910839f016448b41bd80b2232a0ddc059118d068602c88d283170164499418380b224620bec059126905ce02c891282cf4dcc2a5413d9422251c2388a0682671f441f8886882030534022814d0702016417281010c65030602c80c0820b04cc6b68105239a35da082c10519fa0fc46b9404d805a0132082d1f3020a35b2099c10519fa0fb46b94105847a0dd46bb4101845a09f2035c0a3038e0a7a004c24d05e2099c18d806b09d20022079c30f062204a206cc02d0cde03cc02282651826160c31485f901b2440c315825f0472492c0ab8a3f03de034418c85eb0f3e08a4344820702a503ce079831d0b064a5c3158585081603cc2dc8265005a097c60982b7000e07bc1da821a81e7160c94b862b04ca00b412f8c1317be18a42fd82b7241203bc629829a81df098c19140e582023eec7da83bf1aad034602c80ef0816098c4868adb01a20c74022827481a3098c068802d131602a453786750d1629cc0798add021a03942a98ae081e7098c539802d13162b9c42b84730306043456e40ef805a059c1808059063a03cc462892111ee06c41a7891b123a16b407740f38816059c18e802d06020dc40d980f30266193c08281bd06c503ce0d9840b02ce0c74016830106e2016442b83770dd619ec082864f01e605cc92d813c82e7068c4b44167805a0dc405f8045264a01340a1d195010d03ce0798922826700b40d98371017e0dfc375867b020a04cc09ecafd01022662099c1b306fe1bac2c1922b0b4a1244424871f0dc219ec0998995133634744c041338366020405492cd1591) (ReplayFast.packedGroup 6 0x3457b4031801a2c8a015c00d0c71000e2f5838f0f7608a4015879f01ca05e4001402f899a45142dd84cd005e0afc8b8402fa28a170200ac293039e05f420a80dc802309dc20a81bc801b00442c1800d0f164d94018814d022e46542c2803501da0054017825f0391005600680110afa005201ac00d232a160c008858500ae4d942be82df0062053408b80ef00b200d400ac15307260e6c03e801506e61d0a018c0110062160c006809702664012018c00d0022160c3c59289002200342c18057074201b4008800d0b06082c0a980ab00da082c0a9858326ca0e8425d8045001a465484782df0ad6236c39d869b0cb200c4112906880630b7c9b28045074200348ca908f00da082c2c184bb02a6236c01880110ad60fa42a6905f0bbe04a2018c045001a00c426a8e1a80631cec34d8659001a15ac01881770a06070c70f406d808a004400685830ad605ac9449105074201b49b29195211e01c40188d0b00c20fa46ca40718022160c006804502d60b7c944910509aa361c68083e91b1501b60068583019234da008c40b002100d627f802f016a0ba40c2402f801a160c5694011801a180400883f28027019477b8ec90095004601780830022097c01a83d90026006c22a40358926122c2f94011805e020c12f801101360b945b583d8802300bc0368083042a045c03883d90916126c0ed8011002a029c0a280ef02d20a2411f934b006901c6017809f014d01b6044848b07b230d4069402f874201142c2825f02ae28fc01a802e807b030c5f64035801a160c56280d0805f07c43bd81ee801b056c2c291f3006a0034016806d04c60364117802f067e059c433807905e100be205911e801b00d405f802f010600b4171806d00c60c7413180d9007a023c6bf807102a618540d0899312fa26e400689a0811f036405f8263005e020c18e806d005a0b8c01a803d011e0fac0c08d44811f036405f8263005e020c18e806d005a0b8c01a803d0602032c30a8d3300da036405f8263005e0a34041831d00c600b41718035007a0c0406586110c2a04a432382f510e2160c55180a3036e0754351853701ae19dc3b78d9d070613d434a85c90bc900f62c1803d10e206e43cf40358b0602fc0178083154600b40368063051a098c06c8035011e038c43380ad064a075434c86af01ce03e46c99143045e355207cc61507c2363a071c035017e00bc04180630b062a8c01682e300da0c74146826301b200f407181d50d321abc34481fd01f2152c19280e707c206046a140f989fe226c19280e707c21fa45568d4281cf08bc60a408f806a02fc0178083005a0b8c036831d04c60c0406c80cb007a023c071cd3107c234b2047c0d9017e0c04131802f010601b401680350196160c5518063051a0754874808e819704a417a8953140602f657791b70f89023e05f802d05c600bc18e80830ad600f429d85170a2a08bc6a8403d8b0606046a44035817e0c04131802f063a01b401680ad0b0600f406c80bd017e098c017806300da00b40418035015a0a342c18aa303aa1a843428301063a00f4047812302f2421a047c0d90b06032c146812320ae023c9ab8fd305764232065c583017b082443881530782414a01ec0d90d1208242a1812905ea02f430880cb128a00f44a040bd81b2028c50180e3081602f450c40cb8c8e18441a989dd0b9a17943ba872904b902b605f802f0106160c78d406d817e00bc041831d04c60364016840b05c60ed412f81ef1a7e47cc1c787ee809f089c0828209009100be01680bf04c60c8c8f981450296032c2c1856b061a00bc027840b04be01b402c879f0bd60e3c0e9838b0f6e02b2065c0d90b7d02fe8f980cb04c602fc0ab8a3f0b0a039c0a9822881cf032c2c285830472055c51f85eb0f3e08141038d8107d608a2065d1f302ae28fc11c825f045e03642c188790b0a0c6407380cb103203440f840cb8f7e032a073c9c305f1032e01a806b0b0615ac29a80cb01ce3bbc7728ee31d9e3b84308818c81cf15ac0738fef015a3f62073ca3b0b0a091a065cfed1dda1ff451d40c999ee0fa4698409782661f441f38ffa812306ec15885ef0e8901fe0ad806a807719bc064806b007605b4048821d1bed00ee064806b0196039c6fb8fd9045e3e4401d8fed1dc607947f4861500063e9c60d8f55022a21e404b8fe30276002c157816f00fe424c1928fe70d321ac42d140e78192028c04340cb820201aa064d1a100d706246b1806b239a35aa035c1891ac601ac1d08d2880d706246b1806b23e633ea035c06b045e33ec1f88d66818f04d4021814e818704b41058086816708247b84075828e041202bc6890f4204841f3907a80a728444a386c313f1010e0a5804d008646540298075010d014e0a48043232a055c34080570502160c3c58ac5269613948e78295018e199a021c057009a010c8ca808707022622021d195009a021c02b81490166010c02981cd0b7e2b142a3838f0cc20a3c07240438166015c140802d04de010a029c0b300ae01340a4802d232a021c31980c300a6143c51940c3851603f420081110f1608ec2b740b3809a015c14080c9016600b40a48057009a0a048ca8087019207342df8ac50fc20e0410d80c28193465493081b90a0d030e05a808101f20c2c05489628167015c0269195029200b4059896b05b202a428787e08167))) (q (q (ReplayFast.packedGroup 6 0x5c32780ef005a000c06a8103062a0dfc10786e70dd607743b7867b00ce072c04b80290061025e00b817f01a20122033c315000600a404b4011802e193c077802d0006004406a810300f20c541bf80970dce1dbc014c0290175004600b80110602019c016800306b21f140d081bd00f7172c03d406788ce005a008c077002e19bc008807908ce00ac3378011002e03bc0168003061602844338067018e14e440840a1802e03cc007817503560122008c017005603bc016800301420c540558b390f8a0bcc17882211956058413f8429052200447ff40ab80061b9c3b781e1031600a414240a1802e03bc016800305ea0b240d892ad018e0b3a01bc0ef006d0276115811280df096c4e4405986020e0201bc66f009100d60628a40804b01e406b40218c9214e4239806e802f0284001803500b200b400b8079030607cc1308471039e16a40ec82dd0eea1db439486e10ec6008401280b502e5005e001803315ba00b44c58471054200d40508ae50a721bbc00b8bcd148e003c56f8757000a1dbc01b40738a72057202cc07300b20e4c06e866f011a056c5f64073808603743378d1f00b200b4039843b1b3901ce06e866f0006263457884731b3901660508059020202340a4814d007619bc06e807320ae04547848e9518360aa470a802b049a090c8968f9c80e719bc0809277013a01ca02cc0350142016405584fd078a1c24382867d0eae22cc01a80030142060c06b83f1260d02ae001803308da2b7202ccd7f251203746ce4035800600d405d80a50186028403c80ab01ba191c2d4847d0e0e1dcc2f08058816b00ac65582c6814302840018a028143035409480dd014214cc4fe802d128a27ec32685a908e217843b687730ec61d6491886168143035406e866f02a614e4843409d91b602e204cc2cd1f52003a04ac2a90095022e00185be81130b2c01cc039001d021e452811f0445020629a807385a6003a037c1a30eba1e0c8dc404786aa0122011c0030602003c18f814b0cde16fc01180790222035409491cb0cc6179c29e91f30eea043482c8729143645cc4f04023800616fc007811d06aa37340718048802f0d5428585390f0614ba007c00f017602d40078a8309f2008c00189d300f200b44b580df02b9003e00b80810702003c00b808100e602d4011831f113a096c51b400f80de003c05a807309f2460c01680030b7e24fc33784712111003e05a807309f2460c00185bf004601e43378da5020205340cf80470a561acc007406f805a005c04080b500e619340118003006625c40d7806f22be096c51e4073805a000c04491830b7e0324238866f01b2422201bc5cb23d9005e00b800313b200dc00b8023005a1b0c49f406f8006276201bc0d5002f005c052802300f2000c04481b3016a212c06d819b005a07e406440178046000c00e81b306e202d433780d910962fdc19d86e701f21ab403c82fd042200b405181c70056005c0244023806e2a540114037812a02d405f82d1006e0714162403784b6008e04080b500060b5c01681b505b2460c04080bf00060b5c32481630129006e78781e0800701cc00d80230c56442c31492030bee17d4037866f0086022c07585c10c06132c0438b9d258203845ae80370856000a043c0230c5618a404580eb00de480c00d80868117008c315806f0c52480c00d8083007e021e08d8241013a0264053406f8702006c01540238182006e00d910b1eda151c0228567031e0ccc0af401b80de01142b3823d031e19bc8e685470a8203f41c0816517f60f6c00d802305da087c2d7862105b6022c07b808680df48240508119014218ac31485f70246078c07e838100e609041d082bf13ce01bc28e80f5048a02a489e8aa8814318ac050822f01f5048e09180a10c5618a42fa85c1099608bc3c5412381d6482409140fd920203f404180ea81fb240490480fd0247090408cc45b04b2011207ec0a1045e240431580fba6ca1e2a07bc245060e2aa2077c4ff022102b608680ac805f08b401740b99c920ab4796407f80ee01fa05bd15701f6081c09b4085806603bc27f80fc80670474573803302322c6a019c033023a2b9c14f80a50efe1b9c3b786511626478458d4033823a2b9c14f80a50efe1bac33d86e70d9a1c9c07b8651005a26844428043001607b40548aef162600cc67684f100ee067405b80b9018e021455940f7853e047457380a5060203dc5a08b050cde048c526877f0dd21d6437586e1005a26840eb8127063a01242a5817f19560e9458a83c702aa0d5a093c11d005a215c02440f79636208c0524085a472174c90884d704061aa404280f7088d048e08e8121848600aa08ec0a5142246741c08301063e2acc58d87170b9a13ec8e285e304b61dac3e18a4c822f0a6c27d8274822306a406a400d801a09aa045c00d011500260068008814b00340524103801a040a05dc00d0175035600680d481fb00340cc40f9801a0d0a077c00d103d037e00680de81cf003442f40e5801a0bfa071c00d1075037600681e681b3003444c40d3801a16f2068c00d1309032e0068c16819300344b640c3801a0a0a05fc00d04f902b600682568157003457a409f801a296a04dc00d0465025e0068200811f00340fa4089801a2a7a03ec00d165d01c6006895c80db003455d4059801a2bca02bc00d136901160068632806b) (ReplayFast.packedGroup 6 0xa5c6884007800e16640088014800f004400381c7003200440038055000e4a2448081bf0022003c012811f020a012402582b5000203c42a18f6b2242408200cc0550101005690580068023001c8f9801106420e04008c1c7005600444808241049e0944110831d0739004600b802b000e09a40e380110006005400c8001005a090411080fe802b4a2401281c71a4a2e9430e4011800e071c16985990996000c2dd40078cde005412d8011000e0c8c003814b00220ba4045800f002a071c01d8aa7010d004600a825b002e00940e3800705720aec008801f0002008420b8b0d155e0aac07187dc804304244278cab0b45007e01281c7000e0a3415c82bb05d201040008a3b00ba3512008c01504b6002e18e802d0002000c3f74007800e010c0054007800e0b041468015004a007c010801100021c5401a81c7016e28ea010c01f000e0b042d2801504b600948b1802d0002005c4ef821900a204a200fc007058200943554007800e071c169810b002a009400f81a7005a0d7c0a8802100221c540c9402184b6005c06a80190ca218ac000829b116a251c09e87a4803f0a340148001140d001e13c827b038e0b4c00a825b04d2009401081a7005a049409f80010062007c0c981e9000d00c600b80190c5603fa010c1c705a60a3400b8029003200b4010894913de112c5114029806a000451d4015806e022c00a802b006e00c402181c7063e00a2018c0430061010602081fb016501060128858806319bc00a81c9006e003c4808025038e2a8c0008041055e011c4db803104120332023c0251ca603c468b4041804a071c0828d3f136e010201dc025038e011c08f803b1a7e26da023c025038e047c06780ae808303c47af400b804a003c027806b00160abc7ec80490782071c423890b0876010201ac025038e00d2012c04700d20092029c29b01aa00b400180528077071c087402582b605340238025001e01dc04588db146a00ea023c057064200b400b804702520c0403b8001128e02f414d4057805a0e04001804701aa005c0008033128e1b0c14d40478cde024c0238057005602340e3861c80af05341c0404f85460252023c14d00fe081c33780490546009e0078059005600040024021863a04d431585b9177e064200ec027008e0074015809f04e600b44af802106aa006a023c01d0006297200ec01d00020a6200ec01d00f2011c0168956808f011c00e80790056015c010919d009d015e0018032809f003c001801d00f20d545264047803a023c03c80a4803b00dc0078047005a007403882ef021a010c0ac401d806e000c00e800f008e16ac29c85bf00c1011e0018001006500de8ce802a8063392472c81fb1a3d00a600784db21f6021a013c0011381008e0528049020a03940118116804b000c00e4015870200aa000c04300010046116824d1a4900060088017005600040168003004a24040148987099e0884041824101c200440128003005a000401484cf010624040158017130e088412080a302c209fc6558429004e0c04094866f002a01e417e8d9901ce02ea00ac015050d00a60128001025200b433780290092012c0278083001900a60a680258022005c0158001025200b4001866f004a261c26781751956088419c802700520d4c5988b2d157a2cd4184824a805326b44d4851d049626c2013c08506a6034a012c011002e0004016866f0092000c0d4808501a6038c04d8ccd08e22152008c02d00060044042919d004a038c0068158804b00b400880d3000602148ce800f06aa000409481a9013601e403a838080232a54008801ba33a003a008c001025200b4001801104b600a400d809b0152015a00dc02700360092014c6c5052500460008129005a000c00880270052006c12d802584e6257c0128a5c80530a4c59889ad035e14e41e14027846a25ec55e802580f201ca00dc551060a04bc42e81df0ba61b3c0588759216e0992008c0010252026c03e806d004a096c182812f020e027a000c02d000619bc0778001002203548ce800f0626032c05d85bf201605340a58da50a7a01e4056401180020044013825b005a467400783130006006c014807b12b500a68ce800f0b564674007831303ed006e4b089af0aa2006a013c0110c9a000407780030cde00a403c81af22be467412d800f004e0c4c52c81e10eea19ec577402980220004001919d04b600a415e818b0aa2003c189801a805300048ce800f01de19bc0234027808e003a008c001000619bc8ce801100de09c44328a2680234674007801101de011a008c02d0006254c8ce825b001e24f42d5886512950006077802d000619bc0158017002200a401380010592254c0d98031094e219c0ba851d006e0272018c1b30a720742000c0270cde00440778049002e0c5401580290c9e0d84077802d000600c41a8800f00ce0bc40ba8cab04aa09dc2e685ef00be065404885e300021dac2a786c9037648bc0ee817e812316a417d405f8b9a005c18a864f06c2083c95f821303ba1b8c309861102fe017c2a7809080cf0c5432781b302c600de308833a8063005c18a802d0006119c0d040278cde00ac0088029002e193c077802d000606c401b835300620c54107813103ba1ba43ac802700ce0bc40bf82b280cf0c542334031802e0d3c0078353005a000c133886702ea204405482fc8053)) (q (ReplayFast.packedGroup 4 0x392004c9010cde0022002c01d000a003a003c0071dd500360038ee0801703cc00b4009829a0004016800b0012000c08e80a5051a0c7c011817106aa09244a3897704b61adc00e400b805a010c0008009051a000c42b8049001a012a004c00f029a0c84004800b001d00260168009002208bc0158909008900460078083001234fc000802b04820884001854a8013003c000814502960c7401580830602077400482530c3a029c161802d002e02940018033002600441a986e70efe0922008c007001e019477e801107c207042298ef48027001c05286cd0d5a083427d8b1115610046003804901d2004a003c0111202001c0e380150131004600c828d0022001c0e3804300710066337801f0042003c09281c7003246445518011004a013409f824109be0b8402d800107ba04b2010c01f009a00940088019232200f200fc011000e071c0444019838e004400380988023004400c8021003e47cc3378025038e352402083eb1a89007e337801f26ca003c003919501d9008601681c70022003c004824105c6008401f831d02550086007800700c603b200fc025038e352430d83ef0081004600c8043002100660a58019001e0c84000805280330064146808a8033001c32f4011800e004433782090539005600181868023001c0128105055e) (ReplayFast.packedGroup 2 0x241c08003002e0004002866f001200b40038239047600cc1d088130a960d4c09c88ad005e03944de40078012009c1c0800a800b00241c0802d0006000400280090016229c00640058012000c00d802d0242005c3378001000a00cc003800d06a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28625 : (runProg 6 (evenMask 217) (s28625,get4 s28625 0) p28625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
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
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h76 h84 h86 h88 h94 h102 h104 h106 h108 h112
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u76 Z2275 76) 108) 112)
  have u100 := (R u112 (R u108 (R u76 Z2286 76) 108) 112)
  have u124 := (R u112 (R u108 (R u76 Z2287 76) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4328,Z7677,(R u1 Z3 1)⟩,⟨Z979,(R (R Z5266 u84 84) u124 124),Z979,Z979⟩,⟨(R u104 Z2007 104),(R Z6218 u110 110),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z3165 127),(R Z6982 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4584 u100 100) u124 124),(R Z7839 u110 110),(R (R Z190 u84 84) u100 100)⟩,⟨Z1277,(R Z5543 u100 100),Z1277,Z1277⟩,⟨(R u49 Z2512 49),(R Z6503 u94 94),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3413,(R Z7119 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z446 65),Z4827,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5765 u100 100),Z1394,Z1394⟩,⟨Z2669,Z6722,Z2669,Z2669⟩,⟨Z3649,Z7248,Z3649,Z3649⟩⟩,⟨⟨Z695,(R Z5128 u100 100),Z695,Z695⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6031,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u88 Z2898 88),Z6845,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3875,(R Z7392 u110 110),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4410,(R Z7704 u94 94),(R u65 Z27 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2128,(R Z6278 u110 110),Z2128,Z2128⟩,⟨Z3208,(R Z7012 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z239 65),(R Z4670 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1298,(R Z5586 u124 124),Z1298,Z1298⟩,⟨(R u113 Z2537 113),Z6562,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,Z7144,Z3495,Z3495⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4866 u100 100) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1432 76),(R Z5823 u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u113 Z2731 113),Z6746,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3706,(R Z7279 u110 110),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z747 79),(R Z5156 u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6070,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2956 113),(R Z6880 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z4006,Z7458,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4476 u100 100),Z7739,(R u1 Z44 1)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5443,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R Z2162 u44 44),Z6342,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3257 127),Z7043,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4756,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1324,(R Z5656 u106 106),Z1324,Z1324⟩,⟨(R u113 Z2570 113),(R Z6614 u110 110),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,(R Z7177 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u76 Z599 76),(R Z5060 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1499,(R Z5939 u110 110),Z1499,Z1499⟩,⟨(R u86 Z2788 86),Z6769,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3771,Z7306,Z3771,Z3771⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5212 u84 84) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1834,Z6118,Z1834,Z1834⟩,⟨(R (R Z3015 u106 106) u124 124),Z6905,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,⟨Z4146,Z7599,Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4528 u106 106),(R Z7783 u110 110),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5510,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u38 Z2353 38),Z6455,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3327,(R Z7096 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u88 Z391 88),(R Z4781 u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1362,(R Z5712 u100 100),Z1362,Z1362⟩,⟨(R u113 Z2622 113),(R Z6691 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3613,(R Z7227 u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z656 79),Z5101,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5991,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2847 127),(R Z6818 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3842,(R Z7344 u94 94),Z3842,Z3842⟩⟩,⟨⟨Z934,(R (R Z5240 u84 84) u106 106),Z934,Z934⟩,⟨(R u38 Z1930 38),Z6159,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z3092 u44 44),(R Z6928 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩,⟨(R Z4198 u84 84),(R Z7642 u94 94),(R Z4198 u84 84),(R Z4198 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4342 u106 106),Z7685,(R u1 Z7 1)⟩,⟨Z986,(R (R (R Z5271 u84 84) u100 100) u107 107),Z986,Z986⟩,⟨(R Z2029 u111 111),Z6226,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3182,(R Z6990 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z201 1),(R Z4624 u106 106),(R Z7850 u110 110),(R u1 Z201 1)⟩,⟨Z1286,(R Z5548 u100 100),Z1286,Z1286⟩,⟨(R u113 Z2525 113),(R Z6526 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R Z7126 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z452 65),(R Z4842 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1399,(R (R Z5769 u100 100) u106 106),Z1399,Z1399⟩,⟨(R (R Z2695 u84 84) u124 124),Z6729,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3660,Z7254,Z3660,Z3660⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5137,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6039,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2920 49),(R Z6852 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3881,Z7397,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4426,(R Z7720 u94 94),(R u65 Z31 65)⟩,⟨(R u86 Z1058 86),(R Z5304 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2134 u106 106),Z6286,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u128 128),(R Z7023 u110 110),(R (R (R Z3227 u94 94) u110 110) u128 128),(R (R (R Z3227 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4684 u107 107),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1302,(R Z5598 u100 100),Z1302,Z1302⟩,⟨(R u49 Z2542 49),Z6570,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3505,(R Z7159 u110 110),Z3505,Z3505⟩⟩,⟨⟨Z512,(R (R Z4883 u106 106) u107 107),Z512,Z512⟩,⟨Z1453,(R (R Z5850 u106 106) u124 124),Z1453,Z1453⟩,⟨(R u113 Z2739 113),Z6752,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3722,(R Z7289 u110 110),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5176 u106 106) u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1787,(R Z6086 u110 110),Z1787,Z1787⟩,⟨Z2977,Z6884,Z2977,Z2977⟩,⟨(R Z4024 u106 106),Z7577,(R Z4024 u106 106),(R Z4024 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4492 u107 107),Z7746,(R u65 Z64 65)⟩,⟨(R Z1151 u24 24),(R Z5457 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2295,Z6410,Z2295,Z2295⟩,⟨(R u63 Z3266 63),Z7050,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4761 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1334,(R Z5664 u100 100),Z1334,Z1334⟩,⟨(R u113 Z2574 113),Z6622,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3572,Z7185,Z3572,Z3572⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R (R Z5066 u84 84) u106 106),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1506,Z5959,Z1506,Z1506⟩,⟨(R Z2800 u102 102),Z6777,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3794,Z7324,Z3794,Z3794⟩⟩,⟨⟨Z878,(R Z5221 u84 84),Z878,Z878⟩,⟨(R u38 Z1873 38),(R Z6126 u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z3019 63),(R Z6913 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z4160,Z7611,Z4160,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4536,(R Z7792 u110 110),(R u65 Z118 65)⟩,⟨Z1235,Z5521,Z1235,Z1235⟩,⟨(R u38 Z2357 38),Z6470,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3357,Z7104,Z3357,Z3357⟩⟩,⟨⟨Z406,(R Z4803 u100 100),Z406,Z406⟩,⟨Z1369,(R (R Z5732 u106 106) u107 107),Z1369,Z1369⟩,⟨(R u113 Z2633 113),Z6702,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,(R Z7234 u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z660 79),(R Z5105 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5999,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2855,Z6826,Z2855,Z2855⟩,⟨Z3854,(R Z7351 u94 94),Z3854,Z3854⟩⟩,⟨⟨Z960,(R Z5246 u84 84),Z960,Z960⟩,⟨(R u38 Z1934 38),Z6170,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z3096 u44 44),Z6936,(R Z3096 u44 44),(R Z3096 u44 44)⟩,⟨(R Z4212 u84 84),(R Z7648 u110 110),(R Z4212 u84 84),(R Z4212 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4358,(R Z7689 u94 94),(R u65 Z19 65)⟩,⟨(R Z996 u24 24),(R (R Z5276 u84 84) u100 100),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z6234,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨Z3195,Z6995,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z221 65),(R Z4644 u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1290,(R Z5567 u106 106),Z1290,Z1290⟩,⟨(R u113 Z2529 113),Z6538,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,Z7131,Z3456,Z3456⟩⟩,⟨⟨(R Z481 u12 12),(R Z4853 u107 107),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1407,(R (R (R Z5777 u100 100) u107 107) u124 124),Z1407,Z1407⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6735,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3672,(R Z7261 u110 110),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z723 u80 80) u94 94) u110 110),(R Z5146 u124 124),(R (R (R Z723 u80 80) u94 94) u110 110),(R (R (R Z723 u80 80) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6054,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2932 49),Z6860,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3886,Z7424,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4450,(R (R Z7729 u94 94) u110 110),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5312 u84 84) u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2143,Z6302,Z2143,Z2143⟩,⟨(R u63 Z3234 63),(R Z7033 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4704 u124 124),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1306,(R (R Z5615 u100 100) u124 124),Z1306,Z1306⟩,⟨(R u49 Z2546 49),(R Z6587 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,(R Z7168 u110 110),Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4892 u107 107) u124 124),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1471,(R (R Z5862 u107 107) u124 124),Z1471,Z1471⟩,⟨Z2750,Z6756,Z2750,Z2750⟩,⟨Z3739,Z7294,Z3739,Z3739⟩⟩,⟨⟨(R u15 Z761 15),(R Z5185 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1810,Z6094,Z1810,Z1810⟩,⟨Z2987,(R Z6890 u94 94),Z2987,Z2987⟩,⟨Z4046,(R Z7586 u94 94),Z4046,Z4046⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4504,(R Z7763 u110 110),(R u65 Z68 65)⟩,⟨(R u88 Z1159 88),(R (R Z5488 u106 106) u107 107),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2321,Z6426,Z2321,Z2321⟩,⟨(R u63 Z3273 63),Z7056,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z349,(R Z4766 u124 124),Z349,Z349⟩,⟨(R Z1339 u94 94),(R Z5690 u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2593,(R Z6658 u110 110),Z2593,Z2593⟩,⟨Z3579,Z7215,Z3579,Z3579⟩⟩,⟨⟨Z618,(R (R Z5071 u84 84) u124 124),Z618,Z618⟩,⟨Z1513,Z5967,Z1513,Z1513⟩,⟨(R u63 Z2815 63),Z6785,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3813,Z7331,Z3813,Z3813⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5225 u84 84) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1887,Z6134,Z1887,Z1887⟩,⟨(R u63 Z3036 63),Z6917,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z4170,(R Z7629 u110 110),Z4170,Z4170⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4550,Z7796,(R u65 Z129 65)⟩,⟨Z1256,Z5531,Z1256,Z1256⟩,⟨Z2367,Z6483,Z2367,Z2367⟩,⟨Z3378,Z7109,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z420 1),Z4812,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1376,(R Z5737 u106 106),Z1376,Z1376⟩,⟨Z2645,Z6710,Z2645,Z2645⟩,⟨Z3632,(R Z7238 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z683,Z5114,Z683,Z683⟩,⟨Z1606,(R Z6015 u110 110),Z1606,Z1606⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6831 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3861,Z7359,Z3861,Z3861⟩⟩,⟨⟨(R Z965 u84 84),(R (R Z5252 u84 84) u107 107),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1944 38),(R Z6190 u94 94),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z3128 63),Z6969,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4234 u84 84),(R Z7656 u110 110),(R Z4234 u84 84),(R Z4234 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4374,(R Z7695 u94 94),(R u65 Z23 65)⟩,⟨(R Z1044 u22 22),(R Z5291 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2104,(R Z6250 u94 94),Z2104,Z2104⟩,⟨Z3199,Z7000,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z232 65),(R Z4654 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1294,(R (R Z5575 u107 107) u124 124),Z1294,Z1294⟩,⟨(R u113 Z2533 113),(R Z6554 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3488,Z7136,Z3488,Z3488⟩⟩,⟨⟨(R Z485 u12 12),Z4858,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1416,(R Z5787 u100 100),Z1416,Z1416⟩,⟨(R u49 Z2713 49),Z6739,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3697,(R Z7268 u110 110),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5151 u100 100) u107 107),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z6062,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2947 113),Z6871,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3990,Z7444,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4466,Z7733,(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z5424 u106 106),(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2153,Z6314,Z2153,Z2153⟩,⟨(R u63 Z3247 63),Z7037,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4732 u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1317,(R (R Z5636 u106 106) u124 124),Z1317,Z1317⟩,⟨(R u49 Z2550 49),Z6595,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3539,Z7172,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z555 79),Z4902,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1494 u94 94),Z5883,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u38 Z2767 38),Z6763,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3756,Z7301,Z3756,Z3756⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5192 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6102,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z3009,Z6898,Z3009,Z3009⟩,⟨Z4132,(R Z7593 u110 110),Z4132,Z4132⟩⟩⟩,⟨⟨⟨Z87,(R Z4516 u100 100),Z7767,Z87⟩,⟨Z1181,(R Z5498 u107 107),Z1181,Z1181⟩,⟨(R (R Z2343 u110 110) u111 111),Z6442,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3320,Z7065,Z3320,Z3320⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4772 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1349,(R Z5707 u124 124),Z1349,Z1349⟩,⟨(R u49 Z2607 49),Z6666,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3593,Z7221,Z3593,Z3593⟩⟩,⟨⟨(R u79 Z645 79),(R Z5095 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1522 u22 22),Z5982,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u127 Z2837 127),Z6809,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3829,Z7340,Z3829,Z3829⟩⟩,⟨⟨(R u86 Z908 86),(R Z5234 u84 84),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R Z1920 u102 102),Z6147,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z3068 u107 107) u124 124),Z6922,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,⟨(R Z4184 u124 124),(R Z7633 u94 94),(R Z4184 u124 124),(R Z4184 u124 124)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4564 u100 100) u106 106),(R Z7814 u110 110),Z160⟩,⟨Z1262,Z5537,Z1262,Z1262⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6494 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3395,Z7115,Z3395,Z3395⟩⟩,⟨⟨(R u65 Z434 65),(R Z4819 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1389,(R Z5752 u124 124),Z1389,Z1389⟩,⟨Z2664,Z6715,Z2664,Z2664⟩,⟨Z3641,(R (R Z7244 u94 94) u110 110),Z3641,Z3641⟩⟩,⟨⟨Z690,(R Z5120 u106 106),Z690,Z690⟩,⟨(R Z1628 u24 24),Z6023,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2886,(R Z6838 u94 94),Z2886,Z2886⟩,⟨Z3866,Z7371,Z3866,Z3866⟩⟩,⟨⟨Z972,(R (R Z5258 u84 84) u100 100),Z972,Z972⟩,⟨(R Z2001 u40 40),Z6199,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z3153 127),Z6974,(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨Z4314,(R Z7663 u110 110),Z4314,Z4314⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4330 u100 100),(R Z7682 u110 110),(R u1 Z4 1)⟩,⟨Z980,(R Z5267 u84 84),Z980,Z980⟩,⟨(R u104 Z2009 104),(R Z6219 u110 110),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z3166 127),(R Z6983 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z194,(R Z4586 u100 100),Z7841,Z194⟩,⟨Z1282,(R (R Z5544 u100 100) u106 106),Z1282,Z1282⟩,⟨(R u49 Z2515 49),(R (R Z6518 u94 94) u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3417,(R Z7120 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z447 65),(R Z4831 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,(R (R Z5766 u100 100) u124 124),Z1395,Z1395⟩,⟨Z2670,Z6723,Z2670,Z2670⟩,⟨Z3651,Z7249,Z3651,Z3651⟩⟩,⟨⟨Z696,(R Z5131 u106 106),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6034,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6846,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3878,(R Z7394 u110 110),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4418,(R (R Z7708 u94 94) u110 110),(R u65 Z28 65)⟩,⟨(R u86 Z1052 86),(R (R Z5297 u84 84) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z6279 u110 110),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R (R Z3224 u110 110) u128 128),Z7013,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨Z247,(R Z4672 u106 106),Z247,Z247⟩,⟨Z1299,Z5587,Z1299,Z1299⟩,⟨(R u113 Z2538 113),Z6563,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3496,(R Z7148 u110 110),Z3496,Z3496⟩⟩,⟨⟨(R u76 Z497 76),(R Z4867 u100 100),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5836,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2732 113),Z6747,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3710,Z7282,Z3710,Z3710⟩⟩,⟨⟨(R u79 Z748 79),(R Z5165 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,Z6071,Z1765,Z1765⟩,⟨(R u113 Z2958 113),Z6881,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z4008,Z7486,Z4008,Z4008⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4482,Z7740,(R u1 Z45 1)⟩,⟨Z1129,(R Z5447 u106 106),Z1129,Z1129⟩,⟨(R Z2212 u44 44),Z6346,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3261 127),Z7044,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4757,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1328,Z5660,Z1328,Z1328⟩,⟨(R u113 Z2571 113),(R Z6615 u110 110),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3557,Z7178,Z3557,Z3557⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z5061 u84 84),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1501,Z5954,Z1501,Z1501⟩,⟨(R u86 Z2792 86),Z6771,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3773,Z7320,Z3773,Z3773⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5214 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1843 u40 40) u44 44),Z6119,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z3016 u106 106),(R Z6906 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z4148,Z7602,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4530 u107 107),Z7784,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5511 u100 100),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2354,Z6458,Z2354,Z2354⟩,⟨Z3328,Z7097,Z3328,Z3328⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4782 u84 84) u124 124),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1363,(R Z5714 u100 100),Z1363,Z1363⟩,⟨(R u113 Z2623 113),(R Z6694 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3614,Z7228,Z3614,Z3614⟩⟩,⟨⟨(R u79 Z657 79),Z5102,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5994,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2849 127),Z6819,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3847,(R Z7345 u94 94),Z3847,Z3847⟩⟩,⟨⟨Z935,(R (R Z5241 u84 84) u107 107),Z935,Z935⟩,⟨(R u38 Z1931 38),Z6162,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3093,Z6929,Z3093,Z3093⟩,⟨(R Z4202 u84 84),Z7643,(R Z4202 u84 84),(R Z4202 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4344 u106 106),Z7686,(R u1 Z9 1)⟩,⟨Z990,(R (R Z5272 u84 84) u100 100),Z990,Z990⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6227,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨Z3188,(R Z6991 u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u1 Z211 1),(R Z4628 u107 107),(R Z7851 u110 110),(R u1 Z211 1)⟩,⟨Z1287,(R (R Z5549 u100 100) u124 124),Z1287,Z1287⟩,⟨(R u113 Z2526 113),(R Z6527 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,(R Z7127 u94 94),Z3452,Z3452⟩⟩,⟨⟨Z459,Z4848,Z459,Z459⟩,⟨Z1401,(R (R Z5771 u100 100) u106 106),Z1401,Z1401⟩,⟨(R (R Z2696 u84 84) u100 100),Z6730,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3661,Z7255,Z3661,Z3661⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R Z5138 u100 100),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2921 49),Z6854,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3882,Z7413,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4430 u100 100),(R Z7722 u94 94),(R u65 Z32 65)⟩,⟨Z1075,(R (R Z5305 u84 84) u124 124),Z1075,Z1075⟩,⟨(R Z2135 u107 107),Z6287,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u128 128),Z7024,(R (R (R Z3229 u94 94) u110 110) u128 128),(R (R (R Z3229 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4688 u107 107) u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1303,(R Z5601 u106 106),Z1303,Z1303⟩,⟨(R u49 Z2543 49),Z6578,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3506,Z7160,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z524 15),(R Z4886 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1455,(R Z5851 u106 106),Z1455,Z1455⟩,⟨(R u113 Z2743 113),(R Z6753 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3733,Z7290,Z3733,Z3733⟩⟩,⟨⟨(R u79 Z754 79),(R Z5177 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1788,(R Z6087 u110 110),Z1788,Z1788⟩,⟨Z2978,Z6885,Z2978,Z2978⟩,⟨Z4038,(R Z7578 u94 94),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4494,(R Z7755 u110 110),(R u65 Z65 65)⟩,⟨(R Z1154 u24 24),(R (R Z5466 u100 100) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2314,Z6411,Z2314,Z2314⟩,⟨(R u63 Z3268 63),Z7051,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4762 u107 107),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1335 u94 94),(R (R Z5665 u100 100) u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u113 Z2575 113),Z6623,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3574,Z7186,Z3574,Z3574⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z5067 u84 84) u107 107),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1507,Z5962,Z1507,Z1507⟩,⟨Z2806,Z6778,Z2806,Z2806⟩,⟨Z3799,(R Z7328 u110 110),Z3799,Z3799⟩⟩,⟨⟨Z879,(R Z5222 u84 84),Z879,Z879⟩,⟨(R u38 Z1874 38),(R Z6127 u94 94),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z3024 63),Z6914,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R Z4162 u106 106),(R Z7619 u110 110),(R Z4162 u106 106),(R Z4162 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4542,(R Z7793 u110 110),(R u65 Z126 65)⟩,⟨Z1236,(R Z5522 u100 100),Z1236,Z1236⟩,⟨Z2358,(R Z6478 u110 110),Z2358,Z2358⟩,⟨Z3359,Z7106,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z408 1),(R Z4806 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1370,(R Z5733 u106 106),Z1370,Z1370⟩,⟨(R u113 Z2634 113),Z6703,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,Z7235,Z3618,Z3618⟩⟩,⟨⟨Z669,(R Z5108 u106 106),Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6006,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2859,Z6827,Z2859,Z2859⟩,⟨Z3858,(R Z7352 u94 94),Z3858,Z3858⟩⟩,⟨⟨Z961,(R Z5247 u84 84),Z961,Z961⟩,⟨(R u38 Z1941 38),Z6174,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z3097 u44 44),Z6961,(R Z3097 u44 44),(R Z3097 u44 44)⟩,⟨(R (R Z4216 u84 84) u100 100),Z7649,(R (R Z4216 u84 84) u100 100),(R (R Z4216 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4362 u124 124),(R Z7691 u94 94),(R u65 Z20 65)⟩,⟨Z1023,(R (R Z5285 u84 84) u106 106),Z1023,Z1023⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨Z3196,(R Z6997 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z225 65),Z4646,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1291,(R Z5569 u106 106),Z1291,Z1291⟩,⟨(R u113 Z2530 113),Z6539,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7133 u110 110),Z3458,Z3458⟩⟩,⟨⟨(R Z482 u12 12),Z4854,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1409,(R (R Z5778 u100 100) u107 107),Z1409,Z1409⟩,⟨Z2700,Z6736,Z2700,Z2700⟩,⟨Z3680,Z7262,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z726 15),Z5147,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,Z6055,Z1712,Z1712⟩,⟨(R u113 Z2940 113),Z6861,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨(R Z3907 u84 84),(R Z7430 u110 110),(R Z3907 u84 84),(R Z3907 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4452,(R Z7730 u94 94),(R u1 Z37 1)⟩,⟨(R u86 Z1108 86),Z5419,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2144,(R Z6307 u94 94),Z2144,Z2144⟩,⟨(R u63 Z3237 63),Z7034,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4706,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1307,(R Z5616 u100 100),Z1307,Z1307⟩,⟨(R u49 Z2547 49),Z6590,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3522,(R Z7169 u110 110),Z3522,Z3522⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4893 u107 107),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1490,(R Z5866 u124 124),Z1490,Z1490⟩,⟨Z2753,(R Z6760 u110 110),Z2753,Z2753⟩,⟨Z3741,Z7295,Z3741,Z3741⟩⟩,⟨⟨(R u15 Z766 15),Z5186,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1812 u100 100) u107 107),Z6095,(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨Z2989,Z6891,Z2989,Z2989⟩,⟨Z4048,(R Z7587 u94 94),Z4048,Z4048⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4506 u124 124),(R Z7764 u110 110),(R u65 Z69 65)⟩,⟨(R u88 Z1161 88),(R Z5491 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2339,(R Z6434 u110 110),Z2339,Z2339⟩,⟨Z3317,Z7058,Z3317,Z3317⟩⟩,⟨⟨Z353,Z4767,Z353,Z353⟩,⟨(R Z1340 u94 94),(R (R Z5691 u106 106) u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2594,(R Z6659 u110 110),Z2594,Z2594⟩,⟨Z3585,(R Z7216 u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z621 15),(R Z5072 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,Z5970,Z1516,Z1516⟩,⟨(R u63 Z2821 63),Z6790,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3823,(R Z7332 u94 94),Z3823,Z3823⟩⟩,⟨⟨Z888,(R (R Z5228 u84 84) u106 106),Z888,Z888⟩,⟨Z1897,Z6135,Z1897,Z1897⟩,⟨(R u63 Z3037 63),Z6919,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4172,Z7630,Z4172,Z4172⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4552,(R Z7804 u110 110),(R u65 Z130 65)⟩,⟨Z1257,(R Z5532 u100 100),Z1257,Z1257⟩,⟨(R u38 Z2368 38),Z6486,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3392,Z7110,Z3392,Z3392⟩⟩,⟨⟨(R u1 Z423 1),Z4813,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1381,(R Z5740 u107 107),Z1381,Z1381⟩,⟨Z2647,Z6711,Z2647,Z2647⟩,⟨Z3635,(R Z7239 u94 94),Z3635,Z3635⟩⟩,⟨⟨Z685,Z5115,Z685,Z685⟩,⟨Z1618,Z6018,Z1618,Z1618⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6835 u94 94) u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3862,Z7360,Z3862,Z3862⟩⟩,⟨⟨(R Z966 u84 84),(R Z5255 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u38 Z1945 38) u40 40),Z6194,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u63 Z3140 63),Z6970,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4242 u84 84),Z7657,(R Z4242 u84 84),(R Z4242 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4378,(R Z7696 u94 94),(R u65 Z24 65)⟩,⟨(R Z1045 u22 22),(R (R (R Z5292 u84 84) u106 106) u107 107),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2105,Z6254,Z2105,Z2105⟩,⟨Z3200,(R Z7005 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u65 Z233 65),(R Z4656 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1295,(R Z5579 u124 124),Z1295,Z1295⟩,⟨(R u113 Z2534 113),(R Z6555 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3489,(R Z7141 u110 110),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4861 u100 100) u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1421,(R (R Z5788 u100 100) u124 124),Z1421,Z1421⟩,⟨(R u49 Z2718 49),Z6742,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3699,Z7269,Z3699,Z3699⟩⟩,⟨⟨(R u15 Z732 15),(R Z5152 u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z6063,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2952 113),Z6873,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3994,(R Z7449 u110 110),Z3994,Z3994⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4470,Z7735,(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z5429 u124 124),(R u88 (R u86 Z1115 86) 88),(R u88 (R u86 Z1115 86) 88)⟩,⟨Z2154,Z6326,Z2154,Z2154⟩,⟨(R u127 Z3253 127),Z7040,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4751 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1318,(R Z5650 u124 124),Z1318,Z1318⟩,⟨(R u49 Z2551 49),Z6598,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3540,Z7173,Z3540,Z3540⟩⟩,⟨⟨(R u76 Z593 76),(R Z4903 u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1495 u94 94),Z5895,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2775 u22 22),Z6766,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3763,(R Z7303 u110 110),Z3763,Z3763⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5208 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1821,Z6106,Z1821,Z1821⟩,⟨(R (R Z3012 u106 106) u124 124),Z6899,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,⟨Z4134,Z7594,Z4134,Z4134⟩⟩⟩,⟨⟨⟨Z88,Z4522,Z7768,Z88⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5506 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R Z2344 u110 110) u111 111),Z6446,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3323,Z7066,Z3323,Z3323⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4773 u84 84),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1350,(R Z5709 u100 100),Z1350,Z1350⟩,⟨(R u49 Z2609 49),Z6667,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3598,Z7224,Z3598,Z3598⟩⟩,⟨⟨(R u79 Z646 79),(R Z5096 u107 107),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1525 u22 22),Z5983,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 Z2840 127),(R Z6814 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3830,Z7341,Z3830,Z3830⟩⟩,⟨⟨(R Z914 u84 84),(R Z5235 u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1922 u102 102),(R Z6154 u110 110),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3073,Z6923,Z3073,Z3073⟩,⟨Z4186,(R (R Z7639 u94 94) u110 110),Z4186,Z4186⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4568 u100 100) u107 107),Z7815,(R Z162 u12 12)⟩,⟨Z1265,Z5539,Z1265,Z1265⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6495 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3397,Z7116,Z3397,Z3397⟩⟩,⟨⟨(R u65 Z437 65),Z4823,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1390,(R (R Z5761 u100 100) u106 106),Z1390,Z1390⟩,⟨Z2665,Z6719,Z2665,Z2665⟩,⟨Z3642,(R Z7245 u94 94),Z3642,Z3642⟩⟩,⟨⟨Z691,(R Z5125 u124 124),Z691,Z691⟩,⟨Z1629,Z6026,Z1629,Z1629⟩,⟨(R u88 Z2892 88),Z6840,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3868,Z7375,Z3868,Z3868⟩⟩,⟨⟨Z973,(R (R Z5261 u84 84) u106 106),Z973,Z973⟩,⟨(R Z2002 u40 40),Z6202,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z3154 127),(R Z6978 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨Z4318,Z7665,Z4318,Z4318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4332 u100 100),(R Z7683 u110 110),(R u1 Z5 1)⟩,⟨Z984,(R (R Z5269 u84 84) u100 100),Z984,Z984⟩,⟨(R u104 Z2010 104),Z6222,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3175,(R (R Z6988 u94 94) u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z199 1),(R Z4587 u100 100),Z7842,(R u1 Z199 1)⟩,⟨Z1283,(R (R Z5545 u100 100) u107 107),Z1283,Z1283⟩,⟨(R u49 Z2518 49),(R (R Z6519 u94 94) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3418,(R (R Z7124 u94 94) u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z449 65),(R Z4836 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1396,(R Z5767 u100 100),Z1396,Z1396⟩,⟨Z2671,(R Z6727 u110 110),Z2671,Z2671⟩,⟨Z3654,Z7251,Z3654,Z3654⟩⟩,⟨⟨Z697,Z5135,Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6035,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6847,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3879,Z7395,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4420,(R Z7710 u94 94),(R u65 Z29 65)⟩,⟨(R u86 Z1053 86),(R (R Z5300 u84 84) u107 107),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6282,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R (R Z3225 u94 94) u128 128),Z7014,(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4674 u107 107),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1300,(R Z5591 u106 106),Z1300,Z1300⟩,⟨(R u113 Z2540 113),Z6566,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3498,Z7150,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z499 76),Z4878,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1447,(R Z5844 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2733 113),Z6748,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3718,(R Z7287 u110 110),Z3718,Z3718⟩⟩,⟨⟨(R u79 Z749 79),(R Z5173 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1770,Z6078,Z1770,Z1770⟩,⟨Z2965,Z6882,Z2965,Z2965⟩,⟨(R Z4012 u100 100),(R Z7567 u94 94),(R Z4012 u100 100),(R Z4012 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4486 u106 106),(R Z7744 u110 110),(R u65 Z62 65)⟩,⟨Z1141,Z5453,Z1141,Z1141⟩,⟨(R Z2214 u44 44),Z6402,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),Z7047,(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4758 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1329,(R Z5661 u124 124),Z1329,Z1329⟩,⟨(R u113 Z2572 113),Z6618,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3559,Z7180,Z3559,Z3559⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z5062 u84 84),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1503,Z5955,Z1503,Z1503⟩,⟨(R u86 Z2794 86),(R Z6775 u110 110),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3774,(R Z7321 u94 94),Z3774,Z3774⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5215 u84 84) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1844 u40 40) u44 44),Z6122,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R (R Z3017 u106 106) u124 124),Z6907,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,⟨(R Z4150 u100 100),Z7604,(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4532 u107 107),Z7786,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5514 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2355,Z6459,Z2355,Z2355⟩,⟨Z3351,Z7098,Z3351,Z3351⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4783 u84 84),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1364,(R (R Z5715 u100 100) u124 124),Z1364,Z1364⟩,⟨(R u113 Z2624 113),(R Z6695 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3615,Z7229,Z3615,Z3615⟩⟩,⟨⟨(R u79 Z658 79),Z5103,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5995,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2850 127),Z6820,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3848,(R (R Z7349 u94 94) u110 110),Z3848,Z3848⟩⟩,⟨⟨Z940,(R Z5244 u84 84),Z940,Z940⟩,⟨(R u38 Z1932 38),Z6163,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z3094 u44 44),Z6930,(R Z3094 u44 44),(R Z3094 u44 44)⟩,⟨(R Z4206 u84 84),Z7644,(R Z4206 u84 84),(R Z4206 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4346 u107 107),Z7687,(R u1 Z12 1)⟩,⟨(R Z992 u24 24),(R (R Z5274 u84 84) u100 100),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u112 (R u104 Z2065 104) 112),Z6230,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨Z3190,Z6992,Z3190,Z3190⟩⟩,⟨⟨(R u1 Z213 1),Z4632,Z7852,(R u1 Z213 1)⟩,⟨Z1288,(R Z5550 u100 100),Z1288,Z1288⟩,⟨(R u113 Z2527 113),Z6534,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3454,Z7128,Z3454,Z3454⟩⟩,⟨⟨Z478,(R Z4849 u100 100),Z478,Z478⟩,⟨Z1403,(R (R (R Z5772 u100 100) u106 106) u124 124),Z1403,Z1403⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6731,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3670,Z7256,Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z720 u80 80) u94 94) u110 110),(R Z5141 u106 106),(R (R (R Z720 u80 80) u94 94) u110 110),(R (R (R Z720 u80 80) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6050,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2927 49),Z6855,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3883,Z7415,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4444 u106 106),(R (R Z7727 u94 94) u110 110),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R (R Z5310 u84 84) u124 124),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2141,Z6290,Z2141,Z2141⟩,⟨(R u63 Z3232 63),(R Z7031 u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4692 u107 107),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1304,(R Z5606 u124 124),Z1304,Z1304⟩,⟨(R u49 Z2544 49),Z6579,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3510,Z7162,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4887 u106 106) u124 124),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1456,(R (R Z5852 u106 106) u124 124),Z1456,Z1456⟩,⟨(R u113 Z2744 113),Z6754,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3735,Z7291,Z3735,Z3735⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R (R Z5181 u107 107) u124 124),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1789,Z6090,Z1789,Z1789⟩,⟨Z2981,Z6888,Z2981,Z2981⟩,⟨(R Z4042 u124 124),(R (R Z7584 u94 94) u110 110),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4496,Z7756,(R u65 Z66 65)⟩,⟨(R u88 Z1156 88),(R Z5472 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2318,Z6414,Z2318,Z2318⟩,⟨(R u63 Z3269 63),Z7052,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4763,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1336 u94 94),(R Z5669 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u113 Z2576 113),Z6626,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3575,Z7187,Z3575,Z3575⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z5068 u84 84),(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1510,Z5963,Z1510,Z1510⟩,⟨(R u63 Z2808 63),Z6783,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3800,Z7329,Z3800,Z3800⟩⟩,⟨⟨(R Z885 u22 22),(R Z5223 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u38 Z1880 38),Z6130,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z3025 63),Z6915,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R Z4164 u106 106),Z7620,(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4544,Z7794,(R u65 Z127 65)⟩,⟨Z1247,(R Z5525 u106 106),Z1247,Z1247⟩,⟨(R u38 Z2365 38),(R Z6479 u110 110),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3366,(R Z7107 u94 94),Z3366,Z3366⟩⟩,⟨⟨(R u1 Z414 1),Z4810,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1371,(R Z5735 u106 106),Z1371,Z1371⟩,⟨(R u113 Z2635 113),Z6706,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,Z7236,Z3619,Z3619⟩⟩,⟨⟨Z671,Z5112,Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6007,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2880 u40 40),(R Z6829 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3859,Z7356,Z3859,Z3859⟩⟩,⟨⟨Z963,(R (R Z5248 u84 84) u100 100),Z963,Z963⟩,⟨(R u38 Z1942 38),Z6182,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z3124,(R Z6967 u110 110),Z3124,Z3124⟩,⟨(R Z4222 u84 84),Z7650,(R Z4222 u84 84),(R Z4222 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4366,(R (R Z7693 u94 94) u110 110),(R u65 Z21 65)⟩,⟨Z1037,(R Z5289 u84 84),Z1037,Z1037⟩,⟨Z2084,Z6243,Z2084,Z2084⟩,⟨Z3197,Z6998,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z226 65),Z4648,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1292,(R (R Z5570 u106 106) u124 124),Z1292,Z1292⟩,⟨(R u113 Z2531 113),Z6546,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3464,Z7134,Z3464,Z3464⟩⟩,⟨⟨(R Z483 u12 12),Z4856,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1412,(R Z5782 u100 100),Z1412,Z1412⟩,⟨(R u49 Z2706 49),(R Z6737 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3682,Z7263,Z3682,Z3682⟩⟩,⟨⟨(R u15 Z727 15),(R Z5149 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1723 38),(R Z6058 u94 94),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2943 113),Z6862,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3978,(R Z7434 u94 94),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4458,(R Z7731 u94 94),(R u1 Z38 1)⟩,⟨(R u86 Z1109 86),Z5420,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2145,Z6310,Z2145,Z2145⟩,⟨(R u63 Z3238 63),Z7035,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z300,Z4708,Z300,Z300⟩,⟨Z1308,(R (R Z5632 u106 106) u107 107),Z1308,Z1308⟩,⟨(R u49 Z2548 49),Z6591,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3525,Z7170,Z3525,Z3525⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4896 u124 124),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1492,(R Z5868 u124 124),Z1492,Z1492⟩,⟨(R u38 Z2756 38),Z6761,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3742,Z7297,Z3742,Z3742⟩⟩,⟨⟨Z811,(R Z5190 u124 124),Z811,Z811⟩,⟨(R (R Z1813 u100 100) u107 107),Z6098,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2990,Z6893,Z2990,Z2990⟩,⟨(R Z4122 u84 84),Z7588,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4510,(R Z7765 u110 110),(R u65 Z70 65)⟩,⟨(R u88 Z1162 88),(R (R Z5492 u106 106) u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2341,(R Z6435 u110 110),Z2341,Z2341⟩,⟨Z3318,Z7062,Z3318,Z3318⟩⟩,⟨⟨(R Z374 u24 24),(R Z4770 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1341,(R Z5692 u106 106),Z1341,Z1341⟩,⟨(R u49 Z2597 49),Z6662,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3589,Z7218,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z622 15),Z5090,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,Z5978,Z1519,Z1519⟩,⟨(R u63 Z2826 63),Z6791,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3826,Z7333,Z3826,Z3826⟩⟩,⟨⟨(R Z889 u22 22),(R Z5232 u84 84),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1918 u102 102),Z6138,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z3057 127),Z6920,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4178,Z7631,Z4178,Z4178⟩⟩⟩,⟨⟨⟨Z139,(R Z4560 u100 100),(R Z7812 u110 110),Z139⟩,⟨Z1259,Z5534,Z1259,Z1259⟩,⟨(R Z2371 u48 48),Z6487,(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3393,Z7112,Z3393,Z3393⟩⟩,⟨⟨(R u1 Z424 1),Z4815,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1382,(R Z5750 u124 124),Z1382,Z1382⟩,⟨Z2655,Z6713,Z2655,Z2655⟩,⟨Z3637,(R Z7240 u94 94),Z3637,Z3637⟩⟩,⟨⟨Z688,Z5116,Z688,Z688⟩,⟨Z1619,Z6019,Z1619,Z1619⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6836 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3863,Z7361,Z3863,Z3863⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5256 u84 84) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u38 Z1946 38) u40 40),Z6195,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u127 Z3151 127),(R Z6971 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R (R Z4246 u84 84) u124 124),Z7658,(R (R Z4246 u84 84) u124 124),(R (R Z4246 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4396 u106 106),(R (R Z7701 u94 94) u110 110),(R u65 Z25 65)⟩,⟨(R Z1046 u22 22),(R (R Z5293 u84 84) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2108,Z6255,Z2108,Z2108⟩,⟨Z3201,Z7006,Z3201,Z3201⟩⟩,⟨⟨(R u65 Z237 65),(R Z4664 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1296,(R Z5584 u124 124),Z1296,Z1296⟩,⟨(R u113 Z2535 113),Z6558,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3491,Z7142,Z3491,Z3491⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4862 u100 100) u107 107),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1423 76),(R Z5818 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u49 Z2719 49),(R Z6744 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3703,Z7270,Z3703,Z3703⟩⟩,⟨⟨(R u15 Z735 15),(R Z5154 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6066,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2953 113),(R Z6878 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3998,Z7450,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4472,(R Z7737 u110 110),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5430,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2155,(R Z6334 u110 110),Z2155,Z2155⟩,⟨(R u127 Z3254 127),Z7041,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4754,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1322,(R Z5652 u124 124),Z1322,Z1322⟩,⟨(R u113 Z2568 113),Z6599,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3542,Z7175,Z3542,Z3542⟩⟩,⟨⟨(R u76 Z594 76),(R Z5058 u84 84),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1496 u94 94),Z5915,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2781,Z6767,Z2781,Z2781⟩,⟨Z3765,Z7304,Z3765,Z3765⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5210 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1822,Z6107,Z1822,Z1822⟩,⟨(R Z3013 u124 124),Z6900,(R Z3013 u124 124),(R Z3013 u124 124)⟩,⟨Z4138,Z7595,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4524,(R Z7772 u110 110),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5508 u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6450 u94 94),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3324,Z7067,Z3324,Z3324⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4774 u84 84) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1355,(R (R Z5710 u100 100) u106 106),Z1355,Z1355⟩,⟨(R u49 Z2610 49),Z6670,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3601,Z7225,Z3601,Z3601⟩⟩,⟨⟨(R u79 Z647 79),Z5099,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1526 u22 22),(R Z5986 u94 94),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u127 Z2841 127),Z6815,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3831,Z7342,Z3831,Z3831⟩⟩,⟨⟨Z917,(R Z5236 u84 84),Z917,Z917⟩,⟨Z1923,(R Z6155 u110 110),Z1923,Z1923⟩,⟨Z3082,Z6924,Z3082,Z3082⟩,⟨Z4188,(R Z7640 u94 94),Z4188,Z4188⟩⟩⟩,⟨⟨⟨Z164,(R Z4572 u100 100),(R Z7837 u110 110),Z164⟩,⟨Z1267,(R Z5540 u124 124),Z1267,Z1267⟩,⟨(R u49 Z2510 49),(R Z6498 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,Z7117,Z3399,Z3399⟩⟩,⟨⟨(R u65 Z440 65),(R Z4824 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,(R (R Z5762 u100 100) u107 107),Z1392,Z1392⟩,⟨Z2666,(R Z6720 u94 94),Z2666,Z2666⟩,⟨Z3644,(R Z7246 u94 94),Z3644,Z3644⟩⟩,⟨⟨Z693,Z5126,Z693,Z693⟩,⟨(R Z1630 u24 24),Z6027,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6842,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3873,Z7386,Z3873,Z3873⟩⟩,⟨⟨Z974,(R (R Z5262 u84 84) u107 107),Z974,Z974⟩,⟨(R u104 Z2004 104),Z6210,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z3162 127),Z6979,(R u127 Z3162 127),(R u127 Z3162 127)⟩,⟨Z4322,(R Z7674 u110 110),Z4322,Z4322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4338,(R Z7684 u110 110),(R u1 Z6 1)⟩,⟨Z985,(R (R (R Z5270 u84 84) u100 100) u106 106),Z985,Z985⟩,⟨(R u104 Z2013 104),Z6223,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z3177,(R Z6989 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z200 1),(R Z4588 u100 100),(R Z7849 u110 110),(R u1 Z200 1)⟩,⟨Z1285,(R Z5546 u100 100),Z1285,Z1285⟩,⟨(R u49 Z2524 49),(R Z6522 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z7125 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z450 65),Z4838,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1398,(R (R (R Z5768 u100 100) u106 106) u107 107),Z1398,Z1398⟩,⟨(R (R Z2694 u100 100) u124 124),Z6728,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3656,(R Z7253 u110 110),Z3656,Z3656⟩⟩,⟨⟨Z702,(R Z5136 u124 124),Z702,Z702⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6038,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2912,Z6848,Z2912,Z2912⟩,⟨Z3880,Z7396,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4422,(R Z7711 u94 94),(R u65 Z30 65)⟩,⟨(R u86 Z1057 86),(R (R Z5302 u84 84) u107 107),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2133 u106 106) u107 107),Z6283,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R (R (R Z3226 u94 94) u110 110) u128 128),Z7015,(R (R (R Z3226 u94 94) u110 110) u128 128),(R (R (R Z3226 u94 94) u110 110) u128 128)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4676 u107 107),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1301,Z5597,Z1301,Z1301⟩,⟨Z2541,Z6567,Z2541,Z2541⟩,⟨Z3500,Z7151,Z3500,Z3500⟩⟩,⟨⟨(R Z510 u106 106),Z4882,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1452,(R Z5846 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2738 113),Z6751,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3719,(R Z7288 u110 110),Z3719,Z3719⟩⟩,⟨⟨(R u79 Z751 79),(R Z5175 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,Z6079,Z1786,Z1786⟩,⟨Z2968,Z6883,Z2968,Z2968⟩,⟨Z4020,Z7568,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4488 u106 106),Z7745,(R u65 Z63 65)⟩,⟨Z1142,(R Z5454 u100 100),Z1142,Z1142⟩,⟨Z2215,(R Z6406 u94 94),Z2215,Z2215⟩,⟨(R u63 Z3265 63),(R Z7049 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4760,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1330,Z5662,Z1330,Z1330⟩,⟨(R u113 Z2573 113),Z6619,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3560,(R Z7184 u110 110),Z3560,Z3560⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5063 u84 84) u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1504,Z5958,Z1504,Z1504⟩,⟨(R u86 Z2797 86),Z6776,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3793,Z7322,Z3793,Z3793⟩⟩,⟨⟨Z864,(R (R Z5220 u84 84) u124 124),Z864,Z864⟩,⟨Z1871,Z6123,Z1871,Z1871⟩,⟨Z3018,Z6909,Z3018,Z3018⟩,⟨(R Z4152 u100 100),Z7606,(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4534,(R Z7791 u110 110),(R u65 Z117 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5519 u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u38 Z2356 38),Z6462,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3352,(R Z7103 u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4799,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1366,(R Z5716 u100 100),Z1366,Z1366⟩,⟨(R u113 Z2632 113),(R Z6699 u110 110),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,Z7230,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z659 79),Z5104,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5998,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2852 127),(R Z6825 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3849,(R Z7350 u94 94),Z3849,Z3849⟩⟩,⟨⟨Z941,(R (R Z5245 u84 84) u124 124),Z941,Z941⟩,⟨(R u38 Z1933 38),Z6166,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z3095 u44 44),Z6931,(R Z3095 u44 44),(R Z3095 u44 44)⟩,⟨(R Z4210 u84 84),Z7646,(R Z4210 u84 84),(R Z4210 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4350,(R Z7688 u94 94),(R u1 Z18 1)⟩,⟨(R Z995 u24 24),(R (R (R Z5275 u84 84) u100 100) u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u112 (R u104 Z2076 104) 112),Z6231,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨Z3194,Z6993,Z3194,Z3194⟩⟩,⟨⟨Z218,Z4640,Z218,Z218⟩,⟨Z1289,(R Z5564 u124 124),Z1289,Z1289⟩,⟨(R u113 Z2528 113),Z6535,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,Z7129,Z3455,Z3455⟩⟩,⟨⟨(R Z480 u12 12),(R Z4852 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1405,(R (R Z5773 u100 100) u106 106),Z1405,Z1405⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6732,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3671,Z7257,Z3671,Z3671⟩⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),Z5145,(R (R (R Z721 u80 80) u94 94) u110 110),(R (R (R Z721 u80 80) u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6051,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2930 49),(R Z6859 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3885,(R Z7419 u110 110),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z35,(R Z4446 u107 107),(R (R Z7728 u94 94) u110 110),Z35⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5311 u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2142,Z6298,Z2142,Z2142⟩,⟨(R u63 Z3233 63),(R Z7032 u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u86 Z287 86),Z4700,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1305,(R (R Z5610 u100 100) u106 106),Z1305,Z1305⟩,⟨(R u49 Z2545 49),(R Z6586 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3517,(R Z7167 u110 110),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z531 15),(R Z4888 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R (R Z5860 u107 107) u124 124),Z1470,Z1470⟩,⟨(R u113 Z2745 113),Z6755,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3738,Z7292,Z3738,Z3738⟩⟩,⟨⟨(R u15 Z760 15),(R Z5182 u107 107),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1791,Z6091,Z1791,Z1791⟩,⟨Z2984,Z6889,Z2984,Z2984⟩,⟨(R Z4044 u124 124),(R Z7585 u94 94),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4502,Z7758,(R u65 Z67 65)⟩,⟨(R u88 Z1158 88),(R Z5481 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2319,Z6418,Z2319,Z2319⟩,⟨(R u63 Z3271 63),Z7055,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4765,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1337 u94 94),(R Z5671 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u113 Z2577 113),Z6627,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3577,Z7190,Z3577,Z3577⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z5070 u84 84),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1512,Z5966,Z1512,Z1512⟩,⟨(R u63 Z2814 63),Z6784,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3810,Z7330,Z3810,Z3810⟩⟩,⟨⟨(R Z886 u22 22),(R Z5224 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u38 Z1881 38),Z6131,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u63 Z3031 63),Z6916,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨(R Z4168 u107 107),(R Z7628 u110 110),(R Z4168 u107 107),(R Z4168 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4548 u124 124),Z7795,(R u65 Z128 65)⟩,⟨Z1248,(R Z5530 u124 124),Z1248,Z1248⟩,⟨(R u38 Z2366 38),Z6482,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3375,Z7108,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z415 1),(R Z4811 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1375,(R (R Z5736 u106 106) u124 124),Z1375,Z1375⟩,⟨(R u113 Z2636 113),Z6707,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,Z7237,Z3620,Z3620⟩⟩,⟨⟨Z677,(R Z5113 u124 124),Z677,Z677⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6014 u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2881 u24 24),(R Z6830 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3860,(R Z7358 u110 110),Z3860,Z3860⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5251 u84 84) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1943 38),Z6186,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3127 63),Z6968,(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R (R Z4230 u84 84) u107 107),Z7651,(R (R Z4230 u84 84) u107 107),(R (R Z4230 u84 84) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4370,(R Z7694 u94 94),(R u65 Z22 65)⟩,⟨Z1038,(R (R Z5290 u84 84) u124 124),Z1038,Z1038⟩,⟨Z2099,Z6246,Z2099,Z2099⟩,⟨Z3198,Z6999,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4652 u106 106) u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1293,(R Z5571 u106 106),Z1293,Z1293⟩,⟨(R u113 Z2532 113),Z6547,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3465,Z7135,Z3465,Z3465⟩⟩,⟨⟨Z484,(R Z4857 u124 124),Z484,Z484⟩,⟨(R Z1415 u12 12),(R (R Z5786 u100 100) u124 124),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u49 Z2707 49),Z6738,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3686,Z7264,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5150 u100 100) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1736,(R Z6059 u94 94),Z1736,Z1736⟩,⟨(R u113 Z2946 113),(R Z6870 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨(R Z3982 u84 84),(R Z7442 u94 94),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4462 u124 124),(R Z7732 u94 94),(R u1 Z39 1)⟩,⟨(R u86 Z1112 86),(R Z5421 u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2146,Z6311,Z2146,Z2146⟩,⟨(R u63 Z3241 63),Z7036,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4726,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1316,(R Z5635 u106 106),Z1316,Z1316⟩,⟨(R u49 Z2549 49),Z6594,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3536,Z7171,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z550 79),(R Z4901 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1493,(R Z5872 u124 124),Z1493,Z1493⟩,⟨(R u38 Z2761 38),Z6762,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3749,Z7299,Z3749,Z3749⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5191,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u100 100),Z6099,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2998,(R Z6897 u110 110),Z2998,Z2998⟩,⟨Z4130,Z7591,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4512,Z7766,(R u65 Z71 65)⟩,⟨Z1167,(R Z5493 u106 106),Z1167,Z1167⟩,⟨(R (R Z2342 u110 110) u111 111),Z6438,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3319,(R Z7064 u110 110),Z3319,Z3319⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4771 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1343,Z5706,Z1343,Z1343⟩,⟨(R u49 Z2598 49),Z6663,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3591,Z7219,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z634 15),(R Z5092 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1521 u22 22),Z5979,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u127 Z2834 127),Z6808,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3828,(R Z7339 u110 110),Z3828,Z3828⟩⟩,⟨⟨(R u86 Z907 86),(R (R Z5233 u84 84) u124 124),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R Z1919 u102 102),Z6146,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z3062 127),(R Z6921 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨Z4180,Z7632,Z4180,Z4180⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4561 u100 100) u106 106),(R Z7813 u110 110),Z141⟩,⟨Z1260,(R Z5535 u106 106),Z1260,Z1260⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6490,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3394,(R Z7114 u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u1 Z426 1),(R Z4816 u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1388,Z5751,Z1388,Z1388⟩,⟨Z2656,Z6714,Z2656,Z2656⟩,⟨Z3639,(R Z7242 u94 94),Z3639,Z3639⟩⟩,⟨⟨Z689,(R Z5117 u100 100),Z689,Z689⟩,⟨(R Z1627 u24 24),Z6022,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6837 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3864,Z7369,Z3864,Z3864⟩⟩,⟨⟨Z969,(R Z5257 u84 84),Z969,Z969⟩,⟨Z1977,Z6198,Z1977,Z1977⟩,⟨(R u127 Z3152 127),Z6972,(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4250 u84 84),Z7659,(R Z4250 u84 84),(R Z4250 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4402,(R Z7702 u94 94),(R u65 Z26 65)⟩,⟨(R Z1048 u22 22),(R (R Z5295 u84 84) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2109,Z6270,Z2109,Z2109⟩,⟨Z3203,Z7008,Z3203,Z3203⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4668 u106 106) u124 124),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1297,Z5585,Z1297,Z1297⟩,⟨(R u113 Z2536 113),Z6559,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3493,Z7143,Z3493,Z3493⟩⟩,⟨⟨Z491,(R Z4865 u100 100),Z491,Z491⟩,⟨(R u76 Z1426 76),(R Z5822 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2727 113),Z6745,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3704,Z7271,Z3704,Z3704⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5155 u100 100) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6067,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2955 113),(R Z6879 u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z4002,Z7451,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4474 u100 100),Z7738,(R u1 Z43 1)⟩,⟨(R u86 Z1121 86),Z5431,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2156,Z6338,Z2156,Z2156⟩,⟨(R u127 Z3256 127),(R Z7042 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4755,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1323,(R Z5653 u100 100),Z1323,Z1323⟩,⟨(R u113 Z2569 113),Z6607,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3543,Z7176,Z3543,Z3543⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z5059 u84 84),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R Z1497 u94 94),Z5919,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u86 Z2783 86),(R Z6768 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3767,Z7305,Z3767,Z3767⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5211 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1828,Z6110,Z1828,Z1828⟩,⟨(R (R Z3014 u106 106) u124 124),Z6901,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,⟨Z4142,Z7596,Z4142,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4526 u106 106),Z7775,(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5509,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2347 u111 111),Z6454,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3325,Z7072,Z3325,Z3325⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4777 u84 84) u106 106),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1356,(R (R Z5711 u100 100) u107 107),Z1356,Z1356⟩,⟨(R u113 Z2621 113),(R Z6690 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3602,Z7226,Z3602,Z3602⟩⟩,⟨⟨(R u79 Z648 79),(R Z5100 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1553,Z5990,Z1553,Z1553⟩,⟨(R u127 Z2846 127),Z6817,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3832,(R Z7343 u94 94),Z3832,Z3832⟩⟩,⟨⟨Z922,(R (R Z5237 u84 84) u100 100),Z922,Z922⟩,⟨(R u38 Z1929 38),Z6158,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z3086,Z6926,Z3086,Z3086⟩,⟨(R Z4194 u84 84),(R Z7641 u94 94),(R Z4194 u84 84),(R Z4194 u84 84)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4580 u100 100),(R Z7838 u110 110),(R Z165 u12 12)⟩,⟨Z1268,Z5541,Z1268,Z1268⟩,⟨(R u49 Z2511 49),(R Z6499 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R Z7118 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z441 65),Z4825,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R Z5763 u100 100),Z1393,Z1393⟩,⟨Z2667,Z6721,Z2667,Z2667⟩,⟨Z3647,(R Z7247 u94 94),Z3647,Z3647⟩⟩,⟨⟨Z694,Z5127,Z694,Z694⟩,⟨(R Z1631 u24 24),Z6030,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u104 Z2897 104),(R Z6844 u110 110),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3874,Z7387,Z3874,Z3874⟩⟩,⟨⟨Z978,(R Z5265 u84 84),Z978,Z978⟩,⟨(R u104 Z2006 104),Z6211,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z3163 127),Z6980,(R u127 Z3163 127),(R u127 Z3163 127)⟩,⟨Z4326,Z7675,Z4326,Z4326⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28625 ok28625)
