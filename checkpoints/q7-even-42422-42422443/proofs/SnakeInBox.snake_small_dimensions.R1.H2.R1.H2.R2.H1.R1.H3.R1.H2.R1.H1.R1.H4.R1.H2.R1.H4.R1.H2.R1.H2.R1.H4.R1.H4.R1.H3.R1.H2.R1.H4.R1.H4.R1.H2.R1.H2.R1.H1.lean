import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s37480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 101164197019656) (lf 57349)) (node (lf 778263) (lf 109964250480712) (lf 7231970447087142141994) (lf 778263)) (node (lf 57729259987013) (lf 819740897712652316) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 666609717040283660) (lf 1925227) (lf 1925227))) (node (node (lf 40133852274697) (lf 3359055) (lf 7674593209172499939340) (lf 40133852274697)) (node (lf 127555698213000) (lf 927851487487967304) (lf 7674728343549600366652) (lf 127555698213000)) (node (lf 114912858267791) (lf 109955995140142) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224480056519836713138) (lf 1826852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 3391869) (lf 91269397528596) (lf 3422724115)) (node (lf 31339772698647) (lf 102258474074128) (lf 9002947967751213940810) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 837769590544482358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 1044940129527726140) (lf 8389615731) (lf 8389615731))) (node (node (lf 31338296188937) (lf 981891931351760920) (lf 1044938474622779428) (lf 31338296188937)) (node (lf 1423205656265465914) (lf 6715317487938654404632) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1925351) (lf 963880278936961096) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 15839518828) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3522863) (lf 7453376393276635529224) (lf 1335435)) (node (lf 2214830105) (lf 878304194132918326) (lf 129753781469226) (lf 2214830105)) (node (lf 14027399367) (lf 98966516400156) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 9395757068) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3490135) (lf 7231952416195958210572) (lf 5033271307)) (node (lf 1941645) (lf 1135020368882270286) (lf 115461338054716) (lf 1941645)) (node (lf 44535523123217) (lf 1117012562409111598) (lf 44535523123217) (lf 44535523123217)) (node (lf 16712114357) (lf 1044926379995160614) (lf 16712114357) (lf 16712114357))) (node (node (lf 1220629) (lf 10939293760) (lf 108861583835156) (lf 1220629)) (node (lf 9076653869361651826838) (lf 12080513040) (lf 127557442535506) (lf 9076653869361651826838)) (node (lf 15101141145) (lf 9150593966940080570422) (lf 15101141145) (lf 15101141145)) (node (lf 2072701) (lf 1062957271447273535) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 89620667170844) (lf 1098987168514752548) (lf 1269787)) (node (lf 516155) (lf 1116976278525034520) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 981902374027870294) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 7748263089678137262088) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 8707800026287440527368) (lf 9463472261)) (node (lf 319523) (lf 102265520652346) (lf 7748569357542543196210) (lf 319523)) (node (lf 7181393995) (lf 7600959364060951412764) (lf 7181393995) (lf 7181393995)) (node (lf 7449927727) (lf 891817739512496148) (lf 7449927727) (lf 7449927727))) (node (node (lf 15944059559947) (lf 3228003) (lf 107761535320076) (lf 15944059559947)) (node (lf 92487031319406406267060242) (lf 1135030264486920288) (lf 7748569367438147846212) (lf 92487031319406406267060242)) (node (lf 123159329751240) (lf 900822192135667770) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130803) (lf 882810542271004722) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516071190661) (lf 10939269136) (lf 936839987327189028) (lf 99516071190661)) (node (lf 12416622745) (lf 113254932676624) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331803290) (lf 8265069188806141919290) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224719037) (lf 1062958376529264710) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627467) (lf 13087703086) (lf 1062977062656868388) (lf 12550627467)) (node (lf 1630403) (lf 819738702581776408) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 114362027860048) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 765686706262540296) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79187223900077411688054791) (lf 3293509) (lf 8559955859918876213260) (lf 79187223900077411688054791)) (node (lf 10847144907794593103878) (lf 109964249595968) (lf 9002893914660080746552) (lf 10847144907794593103878)) (node (lf 7315529797) (lf 123157382692910) (lf 7315529797) (lf 7315529797)) (node (lf 7852679251) (lf 105015306240036) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 3506545) (lf 8707800028486463782924) (lf 5301985295)) (node (lf 101716973740181) (lf 1008889885857349648) (lf 8560199086184591867974) (lf 101716973740181)) (node (lf 8929206034056095482002) (lf 1008916279774150728) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 113643749955258445950943288) (lf 891817741928415288) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10268893331) (lf 89620398587928) (lf 936846584397053988) (lf 10268893331)) (node (lf 138001394393267) (lf 1117005965339246608) (lf 138001394393267) (lf 138001394393267)) (node (lf 12987084341976450596896) (lf 1008923970718318656) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 909407) (lf 1062963874087403600) (lf 909407) (lf 909407))) (node (node (lf 103914654638221) (lf 123156241842222) (lf 107763280150566) (lf 103914654638221)) (node (lf 98531217785703672605851654) (lf 8265042148516679974936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 882780300131205128) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440925) (lf 7231889363602151653384) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 155659) (lf 3326247) (lf 7305757404690416893960) (lf 155659)) (node (lf 1319063) (lf 119859855130714) (lf 8560172049193664806954) (lf 1319063)) (node (lf 57729259986953) (lf 927827290380156956) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266891) (lf 860280996711710732) (lf 8255266891) (lf 8255266891))) (node (node (lf 10268778631) (lf 3490127) (lf 6936741460621285212172) (lf 10268778631)) (node (lf 10994736874783047434250) (lf 1008916280780783688) (lf 8707746011679214305340) (lf 10994736874783047434250)) (node (lf 131405532717199) (lf 7516717102) (lf 131405532717199) (lf 131405532717199)) (node (lf 1675407239156768882) (lf 134153237332004) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 5570256915) (lf 3539325) (lf 7231925398996240449556) (lf 5570256915)) (node (lf 65424633258023) (lf 123151745138704) (lf 134153975529546) (lf 65424633258023)) (node (lf 1761433) (lf 927841584031465526) (lf 1761433) (lf 1761433)) (node (lf 8255266875) (lf 1004411581708681284) (lf 8255266875) (lf 8255266875))) (node (node (lf 10330428900450345598984) (lf 107212585173016) (lf 909834881834975268) (lf 10330428900450345598984)) (node (lf 103916399665309) (lf 8043483061248158040088) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990891) (lf 1008916275210747976) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 16376389748) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 7158066364012550996100) (lf 3277107) (lf 8560181037701221892104) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 900827140072210486) (lf 7305757427780161077298) (lf 2214797329)) (node (lf 14027399365) (lf 7379517370382741323804) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 1044940126306500620) (lf 7584194661) (lf 7584194661))) (node (node (lf 5033517067) (lf 3490139) (lf 101164465455116) (lf 5033517067)) (node (lf 61026049810471) (lf 117660831318102) (lf 7453376426261984362564) (lf 61026049810471)) (node (lf 6510223433) (lf 136347495825454) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 882798991828877354) (lf 16443547829) (lf 16443547829))) (node (node (lf 1243008891927830546) (lf 89620398407696) (lf 8707773011286746021908) (lf 1243008891927830546)) (node (lf 66524816023607) (lf 900819985864507408) (lf 9003074072938827055186) (lf 66524816023607)) (node (lf 1794139) (lf 927843783054721082) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 909835989198389318) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107144219) (lf 927848736091652124) (lf 945870276460675108) (lf 6107144219)) (node (lf 1564855) (lf 98966247571480) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 1135024762163953750) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 9002641686692668473352) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 8707809033486695284744) (lf 13221601413)) (node (lf 1400995) (lf 963877535123947578) (lf 115460666966066) (lf 1400995)) (node (lf 120410416439435) (lf 9150485866255372320796) (lf 120410416439435) (lf 120410416439435)) (node (lf 131407344877774) (lf 936830092729516052) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1140957189) (lf 3211625) (lf 7674737324360576057356) (lf 1140957189)) (node (lf 102816485367955) (lf 138551552344176) (lf 9002947964452679057476) (lf 102816485367955)) (node (lf 15034097864) (lf 1116994974249844794) (lf 15034097864) (lf 15034097864)) (node (lf 16577880247) (lf 936853737799548978) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312389) (lf 117658683621392) (lf 1098969576328445988) (lf 10537312389)) (node (lf 1531963) (lf 136347495432208) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 9298276008120105762874) (lf 778331) (lf 778331)) (node (lf 1153060609606975676) (lf 13557555274) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1286173) (lf 107214866432046) (lf 7305676356389798494246) (lf 1286173)) (node (lf 11953940559313576148996) (lf 8043618169236979400728) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577798375) (lf 860264503768612872) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 909801896485879816) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 882782497342259212) (lf 13355786375)) (node (lf 15503515783) (lf 119857706909760) (lf 8707755016679445807160) (lf 15503515783)) (node (lf 1495254455284219972) (lf 100059853537326) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 8255332435) (lf 107758515421220) (lf 8255332435) (lf 8255332435))) (node (node (lf 9346855575561) (lf 3277173) (lf 9002956940865608237068) (lf 9346855575561)) (node (lf 134702322573461) (lf 85764994203664) (lf 8707800060372300988486) (lf 134702322573461)) (node (lf 16443400341) (lf 113261778174030) (lf 16443400341) (lf 16443400341)) (node (lf 13872528070710125199416) (lf 12819300408) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159251) (lf 819744752580083736) (lf 891813885987192868) (lf 12282159251)) (node (lf 138001260109979) (lf 117655261069328) (lf 138001260109979) (lf 138001260109979)) (node (lf 1153045214564843680) (lf 123152819290176) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2105583) (lf 14093639762) (lf 2105583) (lf 2105583))) (node (node (lf 846764701413228692) (lf 136350381572142) (lf 108862791794726) (lf 846764701413228692)) (node (lf 127007486189767) (lf 7896134288639582126104) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960349040712) (lf 936853734980976648) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 8560054936911655288840) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 7305793433487435923464) (lf 1204357)) (node (lf 1269903) (lf 13087703152) (lf 7748524317148222898218) (lf 1269903)) (node (lf 57729796874249) (lf 1116978477548290076) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726091) (lf 882810539720867852) (lf 15906726091) (lf 15906726091))) (node (node (lf 110511187370117) (lf 3227987) (lf 8707628891700623392780) (lf 110511187370117)) (node (lf 15771984011) (lf 109964249923656) (lf 108864268189756) (lf 15771984011)) (node (lf 8781650092566125265038) (lf 1008916274136809518) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028083) (lf 882796792805621798) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10403094675) (lf 3441023) (lf 103364025614356) (lf 10403094675)) (node (lf 101717107957927) (lf 100067638165520) (lf 8707809073069113884752) (lf 101717107957927)) (node (lf 16711868617) (lf 1135007169977516086) (lf 16711868617) (lf 16711868617)) (node (lf 16980599003) (lf 936856481008582724) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893321) (lf 89620667023388) (lf 1044942872669356068) (lf 10268893321)) (node (lf 139100906021021) (lf 9297861658262689251352) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990819) (lf 1135017065582559304) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 1099008066416705644) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 7748542312855034740744) (lf 2483101701)) (node (lf 6509830161) (lf 981891933365026870) (lf 7305793456577180106802) (lf 6509830161)) (node (lf 13490495625) (lf 837755300114546716) (lf 13490495625) (lf 13490495625)) (node (lf 16980484325) (lf 81370236092436) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3408225) (lf 7231970430594467725324) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 1008926176385433690) (lf 8560181070686570725444) (lf 11142328850567594819598)) (node (lf 6510223377) (lf 100067638247478) (lf 6510223377) (lf 6510223377)) (node (lf 8121147495) (lf 945860936517435434) (lf 8121147495) (lf 8121147495))) (node (node (lf 86321931657363) (lf 10939121680) (lf 115458653700116) (lf 86321931657363)) (node (lf 1405189058732695606) (lf 1116992771199516688) (lf 9003074085033454960744) (lf 1405189058732695606)) (node (lf 12765696389844703002698) (lf 1116994970222854202) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 114852675792889672658419772) (lf 945864786217418822) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6107127819) (lf 1008913529384468508) (lf 1098992666072973348) (lf 6107127819)) (node (lf 11806492703664705601568) (lf 98966247964696) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443613413) (lf 1117015860944175200) (lf 16443613413) (lf 16443613413)) (node (lf 3383707) (lf 7231790284410349322248) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 8707908112678497615880) (lf 1006706695)) (node (lf 1315106069256880132) (lf 1008913531397734458) (lf 7305757431078695960632) (lf 1315106069256880132)) (node (lf 1053962173196812426) (lf 1116978477548830748) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242088) (lf 14966489108) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771370446980) (lf 3342697) (lf 9002902897670079692812) (lf 85771370446980)) (node (lf 133602945163411) (lf 98966247243792) (lf 127556503011396) (lf 133602945163411)) (node (lf 63227757748243) (lf 117659824472128) (lf 63227757748243) (lf 63227757748243)) (node (lf 9150697582724241866934) (lf 1044940128856637490) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 123158389325840) (lf 891806189405683748) (lf 1237015)) (node (lf 67624059232283) (lf 981894675969933328) (lf 67624059232283) (lf 67624059232283)) (node (lf 1827035) (lf 109958679560256) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 1062960569982378058) (lf 1056891) (lf 1056891))) (node (node (lf 33537319477269) (lf 13086752814) (lf 9002839861568947552294) (lf 33537319477269)) (node (lf 1026930679425286276) (lf 900803493190172696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 105012487553032) (lf 16040911015) (lf 16040911015)) (node (lf 3326229) (lf 1044909887320260616) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355901063) (lf 3424585) (lf 9395535884) (lf 13355901063)) (node (lf 1368201) (lf 10939662400) (lf 8560226100085774745656) (lf 1368201)) (node (lf 1695823) (lf 1135007169977434158) (lf 1695823) (lf 1695823)) (node (lf 16846332147) (lf 111063492804644) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907356971112272592904) (lf 3375481) (lf 8707908114877520871436) (lf 82209907356971112272592904)) (node (lf 134702859460757) (lf 900805692213133328) (lf 127556637229126) (lf 134702859460757)) (node (lf 16443285653) (lf 119858847940698) (lf 16443285653) (lf 16443285653)) (node (lf 17249018101) (lf 1098983324787834936) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429905047) (lf 83567178965016) (lf 1044936275599491108) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 1117012562409111568) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 138546787516480) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 1062964973599031378) (lf 2056431) (lf 2056431))) (node (node (lf 270363) (lf 100067639058486) (lf 111061815083046) (lf 270363)) (node (lf 127007486173319) (lf 963853890657894424) (lf 127007486173319) (lf 127007486173319)) (node (lf 136904835915977) (lf 12818907144) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522847) (lf 7453286321284087955464) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 107761266884616) (lf 1204359)) (node (lf 1564823) (lf 136352529547384) (lf 8560226092389193351210) (lf 1564823)) (node (lf 114912455614661) (lf 98966516006940) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846250187) (lf 909832137485139980) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 3359063) (lf 7305712370893166362636) (lf 1138699)) (node (lf 1941675) (lf 981897981551394894) (lf 9002920938456868274236) (lf 1941675)) (node (lf 6510223439) (lf 1135020364117164078) (lf 6510223439) (lf 6510223439)) (node (lf 16443662517) (lf 1004418176765280294) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013756563) (lf 13086515216) (lf 107762072190996) (lf 12013756563)) (node (lf 135801968418983) (lf 113261777895440) (lf 134154378182736) (lf 135801968418983)) (node (lf 2040009) (lf 9298059833138968330294) (lf 2040009) (lf 2040009)) (node (lf 16846250203) (lf 13154115652) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416393365) (lf 819744752848519196) (lf 945864778902454308) (lf 12416393365)) (node (lf 16980091037) (lf 83567179055128) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 1008919573745631310) (lf 7852597349) (lf 7852597349)) (node (lf 17249018081) (lf 6789032397843495747592) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 9002920909869565952008) (lf 4630618117)) (node (lf 15100813465) (lf 107214598438966) (lf 8707746006181656166450) (lf 15100813465)) (node (lf 15638012041) (lf 1008892084880932892) (lf 15638012041) (lf 15638012041)) (node (lf 7584211023) (lf 860288693830090772) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3514795) (lf 9002857861673805905932) (lf 13624369291)) (node (lf 63225878470707) (lf 1135026965952036954) (lf 111063828348996) (lf 63225878470707)) (node (lf 62127843385361) (lf 100067638640694) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896951) (lf 1044940128319766570) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147925139) (lf 100066497314832) (lf 134150351650836) (lf 12147925139)) (node (lf 101717107974297) (lf 102262098051088) (lf 101717107974297) (lf 101717107974297)) (node (lf 138003407790235) (lf 8265042167208377647162) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025498824900668) (lf 13288333382) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 12550643867) (lf 1116999920441557020) (lf 1098993765584617508) (lf 12550643867)) (node (lf 581699) (lf 819738699360550936) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 105015306608690) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 81372987424776) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 7231790286609372577804) (lf 4764852231)) (node (lf 30239724199943) (lf 1116999922454822970) (lf 7674728341350577111096) (lf 30239724199943)) (node (lf 5436432397) (lf 12080119854) (lf 5436432397) (lf 5436432397)) (node (lf 13577380161132188991568) (lf 1062972117538930708) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3154255887) (lf 3375473) (lf 8707773006888699510796) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 900803493189845008) (lf 9003056050843736145988) (lf 8929043885775664726162)) (node (lf 12470512453668770955282) (lf 136351522422848) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621122665) (lf 860290895269298232) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 136352529055760) (lf 1062942977795899428) (lf 5838675991)) (node (lf 67623924883483) (lf 1135017065582231568) (lf 67623924883483) (lf 67623924883483)) (node (lf 1585337444088922192) (lf 113257214492736) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 1007735) (lf 13959422032) (lf 1007735) (lf 1007735))) (node (node (lf 10478020867438799962124) (lf 117658683621422) (lf 7305793449980110340134) (lf 10478020867438799962124)) (node (lf 47834057990151) (lf 83570400428056) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 860285394489851912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 7748380183268449107976) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13745036271623) (lf 3342667) (lf 6567788564747913576460) (lf 13745036271623)) (node (lf 15637733513) (lf 136352529055808) (lf 129754720993336) (lf 15637733513)) (node (lf 114912858300615) (lf 1008908577555300398) (lf 114912858300615) (lf 114912858300615)) (node (lf 16577880243) (lf 115455096930340) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389081661512712200) (lf 3506553) (lf 9932406804) (lf 10035389081661512712200)) (node (lf 1098981675319574676) (lf 1116978477548142608) (lf 9003056051943247773766) (lf 1098981675319574676)) (node (lf 12618104422856248573974) (lf 1135030263480287328) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018041) (lf 945860937725395004) (lf 17249018041) (lf 17249018041))) (node (node (lf 31337759301653) (lf 900827138058944536) (lf 909830483788398628) (lf 31337759301653)) (node (lf 68723839311931) (lf 138546787516432) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 8265069196502723313736) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 15570108511) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 12080119843) (lf 129753513033766) (lf 221207)) (node (lf 8486466154191170060422) (lf 1116976278525575192) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016101) (lf 1044909887320743944) (lf 16712016101) (lf 16712016101)) (node (lf 3260709) (lf 6936804508817045258248) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 8560117987306438590472) (lf 90117)) (node (lf 778255) (lf 113262785364046) (lf 7305793452179133595690) (lf 778255)) (node (lf 40136939708425) (lf 837755296490569756) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255283307) (lf 105012755988492) (lf 8255283307) (lf 8255283307))) (node (node (lf 9739988966106397196292) (lf 3408207) (lf 7748380185467472363532) (lf 9739988966106397196292)) (node (lf 1400875) (lf 963880284506996808) (lf 7748515319844572790844) (lf 1400875)) (node (lf 131405666967695) (lf 113254932676654) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007157) (lf 127556167467044) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 3416479) (lf 8707610881700160389140) (lf 5570207763)) (node (lf 65424767508519) (lf 4295344144) (lf 115462277578826) (lf 65424767508519)) (node (lf 1843415) (lf 7379535399074901999670) (lf 1843415) (lf 1843415)) (node (lf 8389615723) (lf 1062952873400983612) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330320810210796666888) (lf 1008895936929988632) (lf 1062952873400696868) (lf 10330320810210796666888)) (node (lf 1423205656064114716) (lf 6862891440528599253016) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1990887) (lf 9298122893429356281928) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 16375513151) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3162419) (lf 7674737322161552801800) (lf 1597579)) (node (lf 2214830097) (lf 100066497396790) (lf 134151828045866) (lf 2214830097)) (node (lf 114912455614601) (lf 1116991674104348700) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727060930667) (lf 12818939916) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885804043) (lf 3539287) (lf 7305739392490930634764) (lf 2885804043)) (node (lf 15906349197) (lf 981902379597906006) (lf 127555966140476) (lf 15906349197)) (node (lf 62128917192783) (lf 123152819290158) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549861) (lf 1062972118746890278) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944596496403) (lf 10939662403) (lf 8560181044298291658772) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 136351522422800) (lf 129756465823826) (lf 9076653868811560468630)) (node (lf 16711950489) (lf 1116992771199991862) (lf 16711950489) (lf 16711950489)) (node (lf 68727732084845) (lf 1062957277017636932) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946378259) (lf 107212853215260) (lf 936859778536783908) (lf 1946378259)) (node (lf 516151) (lf 1134990677302951960) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 9150566962934502342742) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 76974940848136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 9002947931467330224136) (lf 10000343173)) (node (lf 352291) (lf 900822190994817082) (lf 114361155321906) (lf 352291)) (node (lf 6107521035) (lf 7896107269240841109532) (lf 6107521035) (lf 6107521035)) (node (lf 7449731119) (lf 891794096455729172) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957195) (lf 3309923) (lf 8560172032700990390284) (lf 1140957195)) (node (lf 102816619602099) (lf 136350381572208) (lf 114362363281476) (lf 102816619602099)) (node (lf 14027440328) (lf 963872586918969402) (lf 14027440328) (lf 14027440328)) (node (lf 16712130791) (lf 891817741525762098) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268876933) (lf 13086752784) (lf 11140382756) (lf 10268876933)) (node (lf 16711622837) (lf 117653516058640) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956382669815962) (lf 9298167921729048674362) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 1062972120894373958) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111115) (lf 100066497314862) (lf 1099005860212703268) (lf 14698111115)) (node (lf 1663171) (lf 9297978751853001097240) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 115461539487826) (lf 7986798631) (lf 7986798631)) (node (lf 3490065) (lf 846751500763168776) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 8707529812508821061644) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 113260637044800) (lf 7674737348549831868472) (lf 10847144912192639614982)) (node (lf 5436383245) (lf 12080513070) (lf 5436383245) (lf 5436383245)) (node (lf 7852679219) (lf 105015708942372) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 3539313) (lf 9002947933666353479692) (lf 13892706443)) (node (lf 134702591025331) (lf 83570400100368) (lf 7748569368537659473990) (lf 134702591025331)) (node (lf 1728709) (lf 109963243290696) (lf 1728709) (lf 1728709)) (node (lf 13872528070710259515448) (lf 1004411580903374904) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268893319) (lf 107212584632344) (lf 11945787428) (lf 10268893319)) (node (lf 138001394393259) (lf 1135020364117164048) (lf 138001394393259) (lf 138001394393259)) (node (lf 17248821457) (lf 117655261069376) (lf 17248821457) (lf 17248821457)) (node (lf 115457138689183988937637950) (lf 1098992671106433104) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914386137229) (lf 123158389325870) (lf 8707745999584586399782) (lf 103914386137229)) (node (lf 98531217821732469624815622) (lf 900803495874592792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 891817738707189768) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490077) (lf 7453250292487068925960) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 7674692286165279014920) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 123157383241824) (lf 8707746001783609655338) (lf 1319055)) (node (lf 57729796874309) (lf 963856087935991836) (lf 57729796874309) (lf 57729796874309)) (node (lf 7181262891) (lf 860285394758287372) (lf 7181262891) (lf 7181262891))) (node (node (lf 110511187370119) (lf 3539279) (lf 7231889365801174908940) (lf 110511187370119)) (node (lf 10994736881380117200906) (lf 109958679560227) (lf 9002893916859104002108) (lf 10994736881380117200906)) (node (lf 8781650092566125297862) (lf 136347495432238) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1675405039932162148) (lf 1004400584578973734) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5570453523) (lf 3359103) (lf 97866467393556) (lf 5570453523)) (node (lf 65424633159703) (lf 7516569616) (lf 9003074068540780544074) (lf 65424633159703)) (node (lf 15101255881) (lf 1008906378532094006) (lf 15101255881) (lf 15101255881)) (node (lf 8255135803) (lf 909834889686761540) (lf 8255135803) (lf 8255135803))) (node (node (lf 10330428900450345582600) (lf 1116982327987077144) (lf 936856480001851428) (lf 10330428900450345582600)) (node (lf 139100906021045) (lf 8264843990133075312664) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925315) (lf 9150593976835685220424) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 1062977068226936936) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1089541) (lf 3309875) (lf 8707754990291166740488) (lf 1089541)) (node (lf 4362346521) (lf 927848737836482614) (lf 103366038880306) (lf 4362346521)) (node (lf 128107132035269) (lf 9150404801462079504412) (lf 128107132035269) (lf 128107132035269)) (node (lf 8389533805) (lf 1062954524816015372) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722763) (lf 3539291) (lf 8560117989505461846028) (lf 9597722763)) (node (lf 61026049777679) (lf 1117010366271782998) (lf 7674737355146901635140) (lf 61026049777679)) (node (lf 7583965257) (lf 138546787516462) (lf 7583965257) (lf 7583965257)) (node (lf 9298276040563618513076) (lf 891817740988891178) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1243006692703223812) (lf 107212584452112) (lf 114359142055956) (lf 1243006692703223812)) (node (lf 66524279136281) (lf 927841584031383568) (lf 129757942218856) (lf 66524279136281)) (node (lf 67626072694859) (lf 981886979388473402) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558077) (lf 1004413780866187334) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3959644179) (lf 963877533110681628) (lf 13959299108) (lf 3959644179)) (node (lf 11806208975238779568160) (lf 900818891721736216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 9298276023513268551766) (lf 15906709733) (lf 15906709733)) (node (lf 3318163) (lf 666607514057605128) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 127552476479496) (lf 13221666949)) (node (lf 1466531) (lf 981886984287633466) (lf 127555295051826) (lf 1466531)) (node (lf 1053962173398212802) (lf 9298059818845317169180) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 62129856946281) (lf 945860935041040404) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1946296333) (lf 3228009) (lf 108861046964236) (lf 1946296333)) (node (lf 133603213615283) (lf 1135043458626453624) (lf 115461874925636) (lf 133603213615283)) (node (lf 1728595) (lf 1135009372759359546) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 945860937054306354) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147990677) (lf 117660831105040) (lf 828755793682972708) (lf 12147990677)) (node (lf 33539064487979) (lf 138546787123216) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 927851479636181056) (lf 778327) (lf 778327)) (node (lf 1153060609606910140) (lf 13556768842) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 15944730714125) (lf 4295344163) (lf 7231925408891845099558) (lf 15944730714125)) (node (lf 15369576645) (lf 837753101091291160) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 666607515869544456) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 936823494652755976) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 909804095509135372) (lf 11208351879)) (node (lf 127005875298439) (lf 119859854393408) (lf 7674755362948341383224) (lf 127005875298439)) (node (lf 12249124497688330010636) (lf 900819985864507438) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 8255332403) (lf 108864469516324) (lf 8255332403) (lf 8255332403))) (node (node (lf 44531361898505) (lf 3309941) (lf 127552744914956) (lf 44531361898505)) (node (lf 103916265447573) (lf 98966515712016) (lf 9002947965552190685254) (lf 103916265447573)) (node (lf 2007237) (lf 1117005969366122574) (lf 2007237) (lf 2007237)) (node (lf 136905775554793) (lf 1044940129259290680) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429642899) (lf 878301993096364056) (lf 936849882931986468) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 1117010363385823248) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 843877) (lf 1117015860944044096) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 14966997074) (lf 2105567) (lf 2105567))) (node (node (lf 846764701413228684) (lf 136352529055790) (lf 8707755006783841157158) (lf 846764701413228684)) (node (lf 113812943986823) (lf 927825093638864920) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196222757368004680) (lf 945860934235734024) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440927) (lf 8707628889501600137224) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 7453367386077380771848) (lf 1335429)) (node (lf 1564827) (lf 136351522422819) (lf 108863060230186) (lf 1564827)) (node (lf 12101424440460528091144) (lf 1134992876326207516) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906726059) (lf 882782499154460684) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 3277139) (lf 6789203536828359393292) (lf 13490004101)) (node (lf 1053944578863022218) (lf 1117002671837872200) (lf 8560181066288524214332) (lf 1053944578863022218)) (node (lf 8781650092016033906830) (lf 109958679560238) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 1004410480183771174) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013707411) (lf 3473791) (lf 7305793440084505690132) (lf 12013707411)) (node (lf 101717107957911) (lf 102266661453840) (lf 9002956978249003581520) (lf 101717107957911)) (node (lf 1843401) (lf 8265042165009354391606) (lf 1843401) (lf 1843401)) (node (lf 16980598971) (lf 945863686705791044) (lf 16980598971) (lf 16980598971))) (node (node (lf 88520954912905) (lf 107212853067804) (lf 1062957271447273508) (lf 88520954912905)) (node (lf 12685058205) (lf 98966247424024) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 9298276015816687157320) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657838145) (lf 5460866824533992112136) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630585349) (lf 3473719) (lf 111059801817096) (lf 4630585349)) (node (lf 6510092321) (lf 1008906383028650038) (lf 7674728338052042227762) (lf 6510092321)) (node (lf 128106595131529) (lf 9150422815860589019164) (lf 128106595131529) (lf 128106595131529)) (node (lf 138554371817700) (lf 747678908379611156) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476787339) (lf 3440993) (lf 7305757406889440149516) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 119857707090010) (lf 8707755023276515573828) (lf 91277957943849737030778894)) (node (lf 7583965201) (lf 900819993112412214) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 12819185706) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516071190675) (lf 13086605328) (lf 8707809040083765051412) (lf 99516071190675)) (node (lf 1405189058262908952) (lf 102258876825616) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 12765696389844703002650) (lf 1135009369000771642) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 14020102025499227619388) (lf 945864779774967878) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 6107389979) (lf 89620667564060) (lf 14093533220) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 1116991673835913240) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 1135030259722092640) (lf 15906676933) (lf 15906676933)) (node (lf 3457287) (lf 7305577260705321746440) (lf 3457287) (lf 3457287)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 9003056017858387312648) (lf 1543577607)) (node (lf 1315106069256880132) (lf 102265521045562) (lf 103366441533496) (lf 1315106069256880132)) (node (lf 8634058124478159274122) (lf 1134992876326748188) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577312605488510992464) (lf 1044940126843371540) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 3244397) (lf 7674755338759085572108) (lf 1171471)) (node (lf 133603213598867) (lf 819738698689216528) (lf 129755526299716) (lf 133603213598867)) (node (lf 12470512453668972421186) (lf 119858847760448) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2039929) (lf 1062954527366152242) (lf 2039929) (lf 2039929))) (node (node (lf 1677910035) (lf 10939662352) (lf 909820588183601188) (lf 1677910035)) (node (lf 32439015923739) (lf 1008916274136809488) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 1117002666804314176) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 1098989372571549770) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 109962102112302) (lf 7231970444888118886438) (lf 33537050976269)) (node (lf 1630279) (lf 927825091357048856) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 74773166325768) (lf 16577781959) (lf 16577781959)) (node (lf 3375385) (lf 1062924286098178056) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3490121) (lf 1044912086343516172) (lf 13356032135)) (node (lf 1908903) (lf 7516741696) (lf 8707800052675719594040) (lf 1908903)) (node (lf 44535523139655) (lf 102258876825646) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443662547) (lf 114362027737124) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035389073414974177288) (lf 3424633) (lf 9003074034455920082956) (lf 10035389073414974177288)) (node (lf 846777897163571348) (lf 927827290380009488) (lf 129755660517446) (lf 846777897163571348)) (node (lf 134154513055892) (lf 1117012566435889242) (lf 134154513055892) (lf 134154513055892)) (node (lf 16712114409) (lf 882810542942093372) (lf 16712114409) (lf 16712114409))) (node (node (lf 7896026202252887867526) (lf 89620398735384) (lf 1062950674377408548) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 123152819290128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 1135043453861691456) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 1062972121699680338) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 107214598996022) (lf 114360350015526) (lf 270359)) (node (lf 8486466157489772093634) (lf 8265123213309972791320) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016103) (lf 9127583752) (lf 16712016103) (lf 16712016103)) (node (lf 3178789) (lf 7674647250169005228040) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 8560172030501967134728) (lf 1335431)) (node (lf 1564815) (lf 138550546030716) (lf 8707800044979138199594) (lf 1564815)) (node (lf 13490512069) (lf 900818891990171676) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 936853735249412108) (lf 16846250155) (lf 16846250155))) (node (node (lf 1006739467) (lf 3408215) (lf 7674647252368028483596) (lf 1006739467)) (node (lf 15906201741) (lf 1008919577168183374) (lf 114361826410556) (lf 15906201741)) (node (lf 7583965263) (lf 1008923970718318638) (lf 7583965263) (lf 7583965263)) (node (lf 16980582645) (lf 12819152934) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161240211) (lf 10939293712) (lf 8560172037099036901396) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 117659824472080) (lf 8707908152260916215888) (lf 7010591510958326464662)) (node (lf 1646745) (lf 927841586313281590) (lf 1646745) (lf 1646745)) (node (lf 16846250171) (lf 14966882372) (lf 16846250171) (lf 16846250171))) (node (node (lf 10805780617) (lf 878301993364799516) (lf 13288128548) (lf 10805780617)) (node (lf 1135011022429913244) (lf 900803493190025240) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047258181) (lf 9150593980134220103758) (lf 7047258181) (lf 7047258181)) (node (lf 141304157634784) (lf 7231754255613330292744) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 7748569334452799012872) (lf 2483200005)) (node (lf 123156108116120) (lf 1116992774085738550) (lf 108863597101106) (lf 123156108116120)) (node (lf 8560226109437932765320) (lf 85769423683612) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584210991) (lf 860290892853379092) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3539297) (lf 7305793435686459179020) (lf 13624500363)) (node (lf 63225610002451) (lf 123156241973344) (lf 8560199085085080240196) (lf 63225610002451)) (node (lf 62128917192721) (lf 1116992775226589238) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798679) (lf 1098983323848310826) (lf 7986798679) (lf 7986798679))) (node (node (lf 86321931657349) (lf 107214597963792) (lf 8707908119275567382548) (lf 86321931657349)) (node (lf 136901614297269) (lf 1116994970222805008) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126021967331868874) (lf 900822187572265018) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139105067245805) (lf 14966898758) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698127515) (lf 1134996726765027356) (lf 15570108452) (lf 14698127515)) (node (lf 614467) (lf 7379517368183718068248) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 107764958093380) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 8559955857719852957704) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617434119) (lf 3195205) (lf 7453151215494289850380) (lf 2617434119)) (node (lf 56628540203047) (lf 1135014320964337722) (lf 107764488110136) (lf 56628540203047)) (node (lf 7315480645) (lf 109963242962990) (lf 7315480645) (lf 7315480645)) (node (lf 1990771) (lf 1098983322371915796) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3441009) (lf 9002920912068589207564) (lf 5301739535)) (node (lf 8929061900174174208146) (lf 927825091356721168) (lf 9003074065242245660740) (lf 8929061900174174208146)) (node (lf 14698602707) (lf 138550545711168) (lf 14698602707) (lf 14698602707)) (node (lf 66528306077753) (lf 846777891391242296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691175955) (lf 138549404860432) (lf 1098971775351734308) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 963883575726948368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401457250336) (lf 1117005965339246656) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 1007727) (lf 14966980688) (lf 1007727) (lf 1007727))) (node (node (lf 86322065875085) (lf 117660831105070) (lf 7453367402570055188518) (lf 86322065875085)) (node (lf 56630687883271) (lf 1116976278525181976) (lf 56630687883271) (lf 56630687883271)) (node (lf 1908841) (lf 860288693024784392) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 91268592222216) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133852209159) (lf 3375437) (lf 6789149493632830849036) (lf 40133852209159)) (node (lf 1515657) (lf 138549404860480) (lf 134152767569976) (lf 1515657)) (node (lf 131405666967755) (lf 102262098051118) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846315731) (lf 516132) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 3539321) (lf 1044916484390027284) (lf 1204243)) (node (lf 1098981675520925844) (lf 1134992876326060048) (lf 114362765934666) (lf 1098981675520925844)) (node (lf 14430134471) (lf 136351522422896) (lf 14430134471) (lf 14430134471)) (node (lf 16712016057) (lf 12616982588) (lf 16712016057) (lf 16712016057))) (node (node (lf 31337759301641) (lf 927848735823216664) (lf 936852081955274788) (lf 31337759301641)) (node (lf 68723570860061) (lf 1135043453861691408) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 927851481917931592) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 15571083368) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 12080930880) (lf 134151559610406) (lf 221199)) (node (lf 8486466157489704943750) (lf 1134990677303492632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638241481) (lf 1062954524547579912) (lf 15638241481) (lf 15638241481)) (node (lf 3309861) (lf 7231952413996934955016) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 8707691939896383438856) (lf 155653)) (node (lf 86441664369572614215221262) (lf 117659825102934) (lf 7674728333653995716650) (lf 86441664369572614215221262)) (node (lf 57729796874311) (lf 85766202310684) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742795) (lf 76972189581324) (lf 7315742795) (lf 7315742795))) (node (node (lf 9740205138888510980100) (lf 3440975) (lf 91268860657676) (lf 9740205138888510980100)) (node (lf 32438747488267) (lf 981894683016511560) (lf 107764756545596) (lf 32438747488267)) (node (lf 131405532717255) (lf 117653516058670) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 127550328922148) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422740499) (lf 3441021) (lf 7231889370199221420052) (lf 3422740499)) (node (lf 65424767508503) (lf 109955994992656) (lf 127556905664586) (lf 65424767508503)) (node (lf 1761481) (lf 9150422830154240180278) (lf 1761481) (lf 1761481)) (node (lf 8389615707) (lf 891820491177246788) (lf 8389615707) (lf 8389615707))) (node (node (lf 10330428900450345598996) (lf 1008913529116033048) (lf 1098981670956531748) (lf 10330428900450345598996)) (node (lf 1423205656265465884) (lf 702645109048705048) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1892547) (lf 8265123239698251857992) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 16376127604) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335443) (lf 3195187) (lf 7748524298456525225992) (lf 1335443)) (node (lf 4362346525) (lf 107214598045750) (lf 9003056036550084984874) (lf 4362346525)) (node (lf 15638012103) (lf 1135006072613863452) (lf 15638012103) (lf 15638012103)) (node (lf 7584194667) (lf 9396019212) (lf 7584194667) (lf 7584194667))) (node (node (lf 5033287691) (lf 3359067) (lf 7453313345080875483148) (lf 5033287691)) (node (lf 129754989936780) (lf 1008923977362178134) (lf 129754989428796) (lf 129754989936780)) (node (lf 53331750412305) (lf 1117015860944044078) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104664461493) (lf 1099000915765919782) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 15944596496389) (lf 136352529055779) (lf 8707754996888236507156) (lf 15944596496389)) (node (lf 1515577) (lf 138550545711120) (lf 134154512400466) (lf 1515577)) (node (lf 16711753881) (lf 9298276005921082507318) (lf 16711753881) (lf 16711753881)) (node (lf 68727732084797) (lf 1062957271447494724) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1946378251) (lf 900809546141335580) (lf 13556596772) (lf 1946378251)) (node (lf 516143) (lf 819754098428919832) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1008923971792142422) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 8559919828922833928200) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221568645) (lf 3522875) (lf 115457848393736) (lf 13221568645)) (node (lf 417827) (lf 900827140340645946) (lf 8560226096787239862322) (lf 417827)) (node (lf 99740291233317385788735498) (lf 8265042150715703230492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943823) (lf 909832138022010900) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946263563) (lf 3342691) (lf 8707745985290935238668) (lf 1946263563)) (node (lf 100617462112403) (lf 136352529055856) (lf 8560226106682844512324) (lf 100617462112403)) (node (lf 15034097870) (lf 1008908583192756282) (lf 15034097870) (lf 15034097870)) (node (lf 16712130743) (lf 1004411580500721714) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147957909) (lf 109964249595920) (lf 1044926379994693668) (lf 12147957909)) (node (lf 16711622809) (lf 123151745286160) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 1116994970223247418) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975724) (lf 1098987173548294214) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698373275) (lf 107214597963822) (lf 1099008059235991588) (lf 14698373275)) (node (lf 1728707) (lf 837753097870065688) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1826879) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 882780298319003656) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 765688905285795852) (lf 10134560903)) (node (lf 12282290311) (lf 113262784528448) (lf 108863999754296) (lf 12282290311)) (node (lf 7315529741) (lf 136351522422830) (lf 7315529741) (lf 7315529741)) (node (lf 7986896979) (lf 105015977410596) (lf 7986896979) (lf 7986896979))) (node (node (lf 13892706439) (lf 3178869) (lf 115458116829196) (lf 13892706439)) (node (lf 103915996995733) (lf 1116976278524854288) (lf 114362497499206) (lf 103915996995733)) (node (lf 2007251) (lf 1117002670831239240) (lf 2007251) (lf 2007251)) (node (lf 13872496543863466164280) (lf 936853738202202168) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282175639) (lf 98966986489880) (lf 846777889042399268) (lf 12282175639)) (node (lf 102816351084699) (lf 981902372551442448) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101206689) (lf 1135024762163740736) (lf 15101206689) (lf 15101206689)) (node (lf 2105595) (lf 14093533247) (lf 2105595) (lf 2105595))) (node (node (lf 6936696433977169445004) (lf 10939662382) (lf 9002893904764476096550) (lf 6936696433977169445004)) (node (lf 98531217821735768159698950) (lf 9150485864056349065240) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 1004411577682149384) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 7674611221371986198536) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 103363220307976) (lf 1106053)) (node (lf 1564833) (lf 123158390014048) (lf 9002893906963499352106) (lf 1564833)) (node (lf 44535120437257) (lf 1008892084880785436) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 860288693293219852) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 3162451) (lf 7305676342096147333132) (lf 13490004103)) (node (lf 12550758539) (lf 109962102440008) (lf 7453376421863937851452) (lf 12550758539)) (node (lf 8191291231262545068174) (lf 138546787123246) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1675407238955417700) (lf 1004403883113906214) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 8707664924895688933396) (lf 82814444134824463330082835)) (node (lf 93696104730989123407855638) (lf 136347495284752) (lf 115462680232016) (lf 93696104730989123407855638)) (node (lf 16711950551) (lf 100063074844726) (lf 16711950551) (lf 16711950551)) (node (lf 16980599027) (lf 909834883244310596) (lf 16980599027) (lf 16980599027))) (node (node (lf 84122774184073) (lf 1116999920173121560) (lf 945863679390810148) (lf 84122774184073)) (node (lf 12685107357) (lf 702645112269930520) (lf 12685107357) (lf 12685107357)) (node (lf 1925283) (lf 9298167929425630068808) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 1099005865245966440) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3326259) (lf 9002902895471056437256) (lf 872488965)) (node (lf 6509830169) (lf 963870386754863158) (lf 8560136024794692288562) (lf 6509830169)) (node (lf 114912455598217) (lf 7379535384781250838556) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429788193594314408036) (lf 1098983321835044876) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3318163) (lf 8707691942095406694412) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 1117010368419266646) (lf 7748524331441874059332) (lf 11142112669538808283150)) (node (lf 5436416017) (lf 1135043453861691438) (lf 5436416017) (lf 5436416017)) (node (lf 2023543) (lf 1004411579963850794) (lf 2023543) (lf 2023543))) (node (node (lf 1243008891726479364) (lf 89620666875920) (lf 8560226080294565445652) (lf 1243008891726479364)) (node (lf 66524816023577) (lf 1008906378532012048) (lf 134155988795496) (lf 66524816023577)) (node (lf 50033349713947) (lf 1008908577555349562) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366077) (lf 936857586962661446) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107127827) (lf 981891931620196380) (lf 1044949469739221028) (lf 6107127827)) (node (lf 11806492703664705601592) (lf 981883685014552600) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443580645) (lf 1008926170815397978) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 6272559592575707807752) (lf 3350935) (lf 3350935)))) (node (node (node (lf 882786900221427845) (lf 3408193) (lf 129751499767816) (lf 882786900221427845)) (node (lf 160531180961796) (lf 981891933633462330) (lf 134152364916786) (lf 160531180961796)) (node (lf 981897982089117834) (lf 927827292662120476) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 70926084186217) (lf 12819005460) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10537246859) (lf 3260777) (lf 8560181039900245147660) (lf 10537246859)) (node (lf 133602810945683) (lf 702645106632753168) (lf 8560235113882099269700) (lf 133602810945683)) (node (lf 63228026216531) (lf 109963242963008) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 12819251250) (lf 16577781943) (lf 16577781943))) (node (node (lf 12147925125) (lf 119859854393360) (lf 846770192460890148) (lf 12147925125)) (node (lf 33539064422427) (lf 927851479636181008) (lf 33539064422427) (lf 33539064422427)) (node (lf 778319) (lf 981894675969933376) (lf 778319) (lf 778319)) (node (lf 1139548161054703804) (lf 14966931530) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537051025429) (lf 10939269166) (lf 8707664934791293583398) (lf 33537051025429)) (node (lf 13490495621) (lf 9150422813661565763608) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 860268901815189512) (lf 15638257831) (lf 15638257831)) (node (lf 3277077) (lf 945830694041714696) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 936825693676011532) (lf 13355835527)) (node (lf 1035927981061849222) (lf 123156241842240) (lf 111063023042616) (lf 1035927981061849222)) (node (lf 1495254455284219916) (lf 100063074762798) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 7718199347) (lf 108858027065380) (lf 7718199347) (lf 7718199347))) (node (node (lf 18143082815497) (lf 3342709) (lf 129751768203276) (lf 18143082815497)) (node (lf 134702859493557) (lf 837755296490422288) (lf 115462009143366) (lf 134702859493557)) (node (lf 1613973) (lf 981902378591273046) (lf 1613973) (lf 1613973)) (node (lf 16712130793) (lf 1044936275599810616) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282159239) (lf 837759151089598488) (lf 945857082320945188) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 1135024762163740688) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 1135030259721961536) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 1044950575089516626) (lf 2105535) (lf 2105535))) (node (node (lf 846763051944411276) (lf 138549404860462) (lf 9002902911963730853926) (lf 846763051944411276)) (node (lf 127008023109831) (lf 9150512885654113337368) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044872) (lf 945830694914506760) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3473695) (lf 6936777487219280986120) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 7674728314962298044424) (lf 1597573)) (node (lf 1826971) (lf 136351522775160) (lf 8560181056392919564330) (lf 1826971)) (node (lf 12101532530700077023240) (lf 819754098697355292) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040943819) (lf 891817738975625228) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490135177) (lf 3293523) (lf 6936777489418304241676) (lf 13490135177)) (node (lf 1548459) (lf 1135017070347386952) (lf 8707755018878469062716) (lf 1548459)) (node (lf 1712209) (lf 1117002666804314158) (lf 1712209) (lf 1712209)) (node (lf 16980549875) (lf 1004411579695415334) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013723795) (lf 3506559) (lf 7453367392674450538516) (lf 12013723795)) (node (lf 135802102669491) (lf 12080119824) (lf 127557308317776) (lf 135802102669491)) (node (lf 2040033) (lf 900819988549009462) (lf 2040033) (lf 2040033)) (node (lf 16846315739) (lf 945863680263340100) (lf 16846315739) (lf 16846315739))) (node (node (lf 10805780629) (lf 98966986522652) (lf 1098986069003108388) (lf 10805780629)) (node (lf 16980091061) (lf 819738698689396760) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 8265105228598277226574) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 630578717038575624) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 8560199052099731406856) (lf 1409392645)) (node (lf 10805813401) (lf 1008913531129298998) (lf 107764085456946) (lf 10805813401)) (node (lf 15638077641) (lf 900805692213428252) (lf 15638077641) (lf 15638077641)) (node (lf 1957999) (lf 860280997248581652) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 3473761) (lf 7453331359479384997900) (lf 13624270987)) (node (lf 1466419) (lf 119859854573658) (lf 9002902928456405270596) (lf 1466419)) (node (lf 62128917192777) (lf 963870387895713846) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 11409285162) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 12080930832) (lf 127553281785876) (lf 99516339626131)) (node (lf 1405189058732695576) (lf 900822184887795728) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 12765696389844702937114) (lf 7896107285733515526202) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020102025499227553852) (lf 1004418178912763974) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10537361555) (lf 107212853608476) (lf 1044950569250865188) (lf 10537361555)) (node (lf 1597507) (lf 1135006072345427992) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 1135043453861691504) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 7453151213295266594824) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 666609713080860684) (lf 2617319431)) (node (lf 1315106069256880132) (lf 107214866874426) (lf 7305793459875714990136) (lf 1315106069256880132)) (node (lf 5436432453) (lf 9298275991627431346204) (lf 5436432453) (lf 5436432453)) (node (lf 13577380161132323242064) (lf 1044916484390510612) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1140973579) (lf 3260781) (lf 111060070252556) (lf 1140973579)) (node (lf 6863008549520194945170) (lf 837753097467133968) (lf 134153572876356) (lf 6863008549520194945170)) (node (lf 12470404365078690807826) (lf 123157382692928) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528440393833) (lf 1062972119552196658) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677910023) (lf 13087146000) (lf 936842186350477348) (lf 1677910023)) (node (lf 67623924949035) (lf 109958679560208) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827023) (lf 1135017065582231616) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 945870277333106768) (lf 1056879) (lf 1056879))) (node (node (lf 10477894764999764770828) (lf 109964249595950) (lf 7305757421183091310630) (lf 10477894764999764770828)) (node (lf 47834058006599) (lf 963853888912883736) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 1004393985495842824) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 1098953083654012936) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 1062926485121433612) (lf 7305658333200028598407)) (node (lf 12416508041) (lf 13087146048) (lf 115461069619256) (lf 12416508041)) (node (lf 100949364644900102929465358) (lf 900822184887795758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443662515) (lf 114355585286180) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389081661512728588) (lf 3449251) (lf 882786895388770324) (lf 10035389081661512728588)) (node (lf 1098981675520925874) (lf 963856087935844368) (lf 134153707094086) (lf 1098981675520925874)) (node (lf 1761367) (lf 123157382824032) (lf 1761367) (lf 1761367)) (node (lf 16712114361) (lf 891817742196850748) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 83567380529176) (lf 1098979471933243428) (lf 1253401)) (node (lf 1548349) (lf 1117015860944044048) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 7896134315027861192776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 1098993770618060882) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 102266662314042) (lf 8707809049979369701414) (lf 270351)) (node (lf 7896134315035445444742) (lf 1008889886931681304) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 14966390792) (lf 15638257865) (lf 15638257865)) (node (lf 3195173) (lf 97865662087176) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 8707745983091911983112) (lf 1597575)) (node (lf 8191210140627507527822) (lf 138551552802940) (lf 115460130095146) (lf 8191210140627507527822)) (node (lf 128106595147973) (lf 963869286773473308) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 945860934504169484) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812045835) (lf 3424599) (lf 97865930522636) (lf 1812045835)) (node (lf 1548429) (lf 1008919579315667022) (lf 8560226102284798001212) (lf 1548429)) (node (lf 5436465169) (lf 117655261069358) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028021) (lf 11140849702) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161436819) (lf 10939293742) (lf 8707745989688981749780) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 119858847760400) (lf 9003056057440805912656) (lf 9076653869361651925158)) (node (lf 2039961) (lf 9150512902146787754038) (lf 2039961) (lf 2039961)) (node (lf 16846119099) (lf 1044942878508122180) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393353) (lf 837759151358033948) (lf 1044943972181000228) (lf 12416393353)) (node (lf 1564735) (lf 1008889885857529880) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 1117005965339525198) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 7305541231908302716936) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 114358336749576) (lf 4630683653)) (node (lf 1335331) (lf 1116999922186387510) (lf 8707755013380910923826) (lf 1335331)) (node (lf 1663051) (lf 1116978477548437532) (lf 1663051) (lf 1663051)) (node (lf 7449960527) (lf 882810540257738772) (lf 7449960527) (lf 7449960527))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 7453367388276404027404) (lf 7453250302387237781643)) (node (lf 11289920813158002606098) (lf 123158389456992) (lf 8707773037675025088580) (lf 11289920813158002606098)) (node (lf 123709085573321) (lf 1135007173736103990) (lf 123709085573321) (lf 123709085573321)) (node (lf 7986798647) (lf 860290894866645042) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339658901) (lf 102265520603152) (lf 882796790993436708) (lf 99516339658901)) (node (lf 12416639129) (lf 1135009369000722448) (lf 12416639129) (lf 12416639129)) (node (lf 999919527894007962) (lf 9150485882748046737466) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067245757) (lf 1044943978019749958) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12550627475) (lf 1135014318951071772) (lf 15838576676) (lf 12550627475)) (node (lf 680003) (lf 7600878297068635340824) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 108864469721158) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 8707529810309797806088) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764917767) (lf 3227973) (lf 7674512144379207122956) (lf 4764917767)) (node (lf 56628003266567) (lf 109962102112320) (lf 8560172056890246201400) (lf 56628003266567)) (node (lf 5033730061) (lf 113261777895470) (lf 5033730061) (lf 5033730061)) (node (lf 7986913395) (lf 122606686879780) (lf 7986913395) (lf 7986913395))) (node (node (lf 3154239499) (lf 3457393) (lf 114358605185036) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 963853888912556048) (lf 7674755370644922777670) (lf 8929061901273685835922)) (node (lf 14430134419) (lf 927851486481334344) (lf 14430134419) (lf 14430134419)) (node (lf 70926621024313) (lf 882810542673657912) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 5838659591) (lf 138551552344080) (lf 846774590507466788) (lf 5838659591)) (node (lf 94905178124558541550600218) (lf 1008919572671741968) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585337444088922144) (lf 1135020364117164096) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 974959) (lf 1044949475577888848) (lf 974959) (lf 974959))) (node (node (lf 103914386186381) (lf 119857706909742) (lf 7674728331454972461094) (lf 103914386186381)) (node (lf 98531217821735768226848834) (lf 1134990677303099416) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642343) (lf 860290892048072712) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375389) (lf 9002758780282980319240) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13745036271621) (lf 3391821) (lf 6936723446222775697420) (lf 13745036271621)) (node (lf 1908921) (lf 138546787147840) (lf 8707908139066776682552) (lf 1908921)) (node (lf 114912858300559) (lf 1116994970222805038) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846315699) (lf 1564708) (lf 16846315699) (lf 16846315699))) (node (node (lf 1543675923) (lf 3187075) (lf 1062930883167944724) (lf 1543675923)) (node (lf 1499191) (lf 12079972368) (lf 8560226109981379395658) (lf 1499191)) (node (lf 16577650887) (lf 138550545711216) (lf 16577650887) (lf 16577650887)) (node (lf 9445854497302812360888) (lf 12819333180) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18143619751945) (lf 963859940656201752) (lf 945859281344233508) (lf 18143619751945)) (node (lf 68723839311901) (lf 702645107840745496) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 9298086864632337252424) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 15839256684) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778267) (lf 12080144448) (lf 97867943788586) (lf 778267)) (node (lf 1646665) (lf 9298275989428408090648) (lf 1646665) (lf 1646665)) (node (lf 16712016073) (lf 1098983321566609416) (lf 16712016073) (lf 16712016073)) (node (lf 3326245) (lf 7305739390291907379208) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 7231970428395444469768) (lf 155655)) (node (lf 1319067) (lf 117660831875158) (lf 107763548586026) (lf 1319067)) (node (lf 44535120453641) (lf 900805692213280796) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315742763) (lf 1004393985764278284) (lf 7315742763) (lf 7315742763))) (node (node (lf 9740205143286557491204) (lf 3457359) (lf 8707610877302113878028) (lf 9740205143286557491204)) (node (lf 58827831894059) (lf 1008916278633300040) (lf 8560172059089269456956) (lf 58827831894059)) (node (lf 113813078204559) (lf 123151745286190) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936103172250681444) (lf 129755190755364) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3422773267) (lf 3506557) (lf 8707628896098669903892) (lf 3422773267)) (node (lf 30239992635415) (lf 117653515911184) (lf 129755928952906) (lf 30239992635415)) (node (lf 2040023) (lf 900819985864589366) (lf 2040023) (lf 2040023)) (node (lf 8389615675) (lf 891820484734795844) (lf 8389615675) (lf 8389615675))) (node (node (lf 10330428896601853558792) (lf 89620399128600) (lf 891820483057057828) (lf 10330428896601853558792)) (node (lf 12685107381) (lf 7379400274593406222360) (lf 12685107381) (lf 12685107381)) (node (lf 1892515) (lf 981894677446475848) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 16375513183) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597587) (lf 3227955) (lf 108860778528776) (lf 1597587)) (node (lf 6509830173) (lf 900819991971561526) (lf 6936804531906789441586) (lf 6509830173)) (node (lf 13490512009) (lf 819740898383806492) (lf 13490512009) (lf 13490512009)) (node (lf 8389501035) (lf 14966423564) (lf 8389501035) (lf 8389501035))) (node (node (lf 2885902347) (lf 3391835) (lf 7674674273965792755724) (lf 2885902347)) (node (lf 25841409253391) (lf 117658683834454) (lf 134153036005436) (lf 25841409253391)) (node (lf 62127843434513) (lf 1135030259721961518) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980549813) (lf 882810541734133802) (lf 16980549813) (lf 16980549813))) (node (node (lf 10182728842672787832836) (lf 138551552344099) (lf 111060607123476) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 100059853537296) (lf 8707908153360427843666) (lf 35737953558553)) (node (lf 1117015867253129368) (lf 900822184887844922) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727732019261) (lf 1098986074036666436) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 3959660571) (lf 900827138327379996) (lf 1062960569982205988) (lf 3959660571)) (node (lf 1564859) (lf 837768496938434584) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 1117010363386036310) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 8707493781512778776584) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3277117) (lf 8560235080896750436360) (lf 10000375941)) (node (lf 1368227) (lf 963872585778118714) (lf 8707800049377184710706) (lf 1368227)) (node (lf 129207314800843) (lf 900805694897848348) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 936853735786283028) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559941) (lf 3178857) (lf 9002893890470824935436) (lf 15944059559941)) (node (lf 133602945179827) (lf 138549404860528) (lf 8707800059272789360708) (lf 133602945179827)) (node (lf 123159329751240) (lf 102266661896250) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577880279) (lf 909832140035276850) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339626117) (lf 113262784528400) (lf 1062940778772611108) (lf 99516339626117)) (node (lf 1116994424628740248) (lf 7516717072) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 794719) (lf 1135009369001164858) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 1099000917913403462) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043618171440365453450) (lf 102265520603182) (lf 7231889380094826070054) (lf 8043618171440365453450)) (node (lf 1613893) (lf 7379535382582227583000) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 127556167467103) (lf 16040927463) (lf 16040927463)) (node (lf 3391763) (lf 891787497707962376) (lf 3391763) (lf 3391763)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 828739301008506892) (lf 11208302727)) (node (lf 15503646887) (lf 117658683621440) (lf 8560181064089500958776) (lf 15503646887)) (node (lf 7315431437) (lf 138550545711150) (lf 7315431437) (lf 7315431437)) (node (lf 7986896947) (lf 107764957872164) (lf 7986896947) (lf 7986896947))) (node (node (lf 113259295359110) (lf 3195253) (lf 8707809035685718540300) (lf 113259295359110)) (node (lf 134702859460787) (lf 1134990677302771728) (lf 8560226107782356140102) (lf 134702859460787)) (node (lf 1728661) (lf 1135017069340753992) (lf 1728661) (lf 1728661)) (node (lf 13872528070710259417144) (lf 945860937456959544) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429659287) (lf 107214464548888) (lf 882806686598234148) (lf 14429659287)) (node (lf 138001260109995) (lf 1008923970718318608) (lf 138001260109995) (lf 138001260109995)) (node (lf 17248821409) (lf 1008926169741606976) (lf 17248821409) (lf 17248821409)) (node (lf 2105591) (lf 14094426194) (lf 2105591) (lf 2105591))) (node (node (lf 720662262378037388) (lf 13087146030) (lf 7748524314949199642662) (lf 720662262378037388)) (node (lf 118211393167559) (lf 9298059816646293913624) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196226605860044900) (lf 909832137216704520) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 93467615510536) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 8560136001704948105224) (lf 1138821)) (node (lf 1269911) (lf 12080930928) (lf 7674737340853250474026) (lf 1269911)) (node (lf 57729259970569) (lf 85769423536156) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 860290892316508172) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268778629) (lf 3195219) (lf 93467883945996) (lf 10268778629)) (node (lf 15772115115) (lf 109958679560259) (lf 7674737350748855124028) (lf 15772115115)) (node (lf 8781650092566125297806) (lf 981894675969933358) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675407239156768868) (lf 846767995786592294) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 10134659219) (lf 3408255) (lf 101165002326036) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 138546786975760) (lf 8560235120479169036368) (lf 93696104730989123407757334)) (node (lf 15101255833) (lf 1116992771199598646) (lf 15101255833) (lf 15101255833)) (node (lf 16980599019) (lf 936856487451033668) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893333) (lf 1135014318682636312) (lf 13153894436) (lf 10268893333)) (node (lf 16980091067) (lf 9150287705672744402968) (lf 16980091067) (lf 16980091067)) (node (lf 1990851) (lf 1117002666804641864) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 1099008064269221996) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 7674755336560062316552) (lf 1409359877)) (node (lf 4362346513) (lf 963877534855512118) (lf 8707709977384637136946) (lf 4362346513)) (node (lf 15638012101) (lf 8264979100320919928860) (lf 15638012101) (lf 15638012101)) (node (lf 16980484331) (lf 105013292859412) (lf 16980484331) (lf 16980484331))) (node (node (lf 11476770955) (lf 3375457) (lf 9002839847275296391180) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 1135024766928781398) (lf 108864805060676) (lf 11142328850567594852366)) (node (lf 7584096337) (lf 837769598329110582) (lf 7584096337) (lf 7584096337)) (node (lf 8121147507) (lf 909832139498405930) (lf 8121147507) (lf 8121147507))) (node (node (lf 1243008891927830532) (lf 107212852920336) (lf 8707800032884510294036) (lf 1243008891927830532)) (node (lf 1405158271937331224) (lf 100063074762768) (lf 134156257230956) (lf 1405158271937331224)) (node (lf 67626072629275) (lf 102262098100282) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025499227619436) (lf 936857580520210502) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959644171) (lf 1008895937198424092) (lf 1062963868517138468) (lf 3959644171)) (node (lf 96718788228421268288241696) (lf 1008905282778824728) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638241477) (lf 9150593986731289870426) (lf 15638241477) (lf 15638241477)) (node (lf 3482023) (lf 6567707497755597504520) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1105927) (lf 3440961) (lf 134149546344456) (lf 1105927)) (node (lf 160535408844834) (lf 1008908582051905594) (lf 7231970454783723536440) (lf 160535408844834)) (node (lf 1053955576127045770) (lf 9298167905236374257692) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129722695761) (lf 9932890132) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10537246853) (lf 3309929) (lf 8707754992490189996044) (lf 10537246853)) (node (lf 133603213631667) (lf 83565970915344) (lf 8707809066472044118084) (lf 133603213631667)) (node (lf 50033618214931) (lf 113261777895488) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 14966734898) (lf 16577650871) (lf 16577650871))) (node (node (lf 6641530511650192507012) (lf 123156241842192) (lf 882798990016725028) (lf 6641530511650192507012)) (node (lf 67624059232299) (lf 963880277192015888) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843423) (lf 1008916274136809536) (lf 1843423) (lf 1843423)) (node (lf 1153060609204256956) (lf 1062960575552520266) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 18143888187405) (lf 4496818222) (lf 6936804525309719674918) (lf 18143888187405)) (node (lf 15369543813) (lf 9297996766251510611992) (lf 15369543813) (lf 15369543813)) (node (lf 16040911047) (lf 666607518017028104) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 9127100424) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11208417415) (lf 3375433) (lf 945832893064970252) (lf 11208417415)) (node (lf 1515687) (lf 123158389325888) (lf 114361557975096) (lf 1515687)) (node (lf 1495254455284170764) (lf 1116992771199516718) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 16577896691) (lf 122608834625572) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 3252619) (lf 134149814779916) (lf 44531361882121)) (node (lf 134702591025301) (lf 85766202163216) (lf 8560235114981610897478) (lf 134702591025301)) (node (lf 2007189) (lf 117659824685142) (lf 2007189) (lf 2007189)) (node (lf 141303956283625) (lf 1062954527768805432) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 878304192119652376) (lf 12348489764) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 1008926169741606928) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 136347495825472) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 1044950569250971730) (lf 2056439) (lf 2056439))) (node (node (lf 846764701413179532) (lf 138551552344110) (lf 7674755353052736733222) (lf 846764701413179532)) (node (lf 118211393151111) (lf 8043744270026546003992) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860028488) (lf 9127321608) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3490079) (lf 7231925392399170682888) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 7748515291257270468616) (lf 1138823)) (node (lf 1237135) (lf 136351522422851) (lf 9002902914162754109482) (lf 1237135)) (node (lf 12101532530700077006856) (lf 837768497206870044) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16040943787) (lf 1004411577950584844) (lf 16040943787) (lf 16040943787))) (node (node (lf 900803497552822404) (lf 3342675) (lf 7231925394598193938444) (lf 900803497552822404)) (node (lf 1400973) (lf 963883583041880142) (lf 111063291478076) (lf 1400973)) (node (lf 5436465225) (lf 1135017065582231598) (lf 5436465225) (lf 5436465225)) (node (lf 139104664576181) (lf 1004413778718703654) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 3539327) (lf 7674728321559367811092) (lf 14161207443)) (node (lf 100617327796375) (lf 109963242962960) (lf 129756331606096) (lf 100617327796375)) (node (lf 1843353) (lf 9150485880549023481910) (lf 1843353) (lf 1843353)) (node (lf 16846315707) (lf 13154902084) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268876937) (lf 107214464581660) (lf 936857579513495588) (lf 10268876937)) (node (lf 139100905971869) (lf 837753097467314200) (lf 139100905971869) (lf 139100905971869)) (node (lf 7315726437) (lf 9150548944137946316878) (lf 7315726437) (lf 7315726437)) (node (lf 17249050849) (lf 6567671468958578475016) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483134469) (lf 3178809) (lf 8707773004689676255240) (lf 2483134469)) (node (lf 15100813469) (lf 100066497790006) (lf 8560172053591711318066) (lf 15100813469)) (node (lf 14027399305) (lf 927827290380304412) (lf 14027399305) (lf 14027399305)) (node (lf 7584211051) (lf 801722103908155412) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476885643) (lf 3490145) (lf 103363488743436) (lf 11476885643)) (node (lf 32439284424723) (lf 1117012567442522202) (lf 7674755369545411149892) (lf 32439284424723)) (node (lf 53331750363153) (lf 1008906384169500726) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896983) (lf 14966669354) (lf 7986896983) (lf 7986896983))) (node (node (lf 10537312403) (lf 13087703056) (lf 129752305074196) (lf 10537312403)) (node (lf 12416639157) (lf 963872580610506768) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 8043681238323460374586) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020088513050675347516) (lf 13289119814) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10537361547) (lf 1116982328255512604) (lf 1062964968028782628) (lf 10537361547)) (node (lf 565315) (lf 6863008534118911098904) (lf 565315) (lf 565315)) (node (lf 1099008067021611204) (lf 105014769737770) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293449) (lf 7674512142180183867400) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 6789068428839538032652) (lf 4764803079)) (node (lf 1368103) (lf 1116994973108994106) (lf 7453367412465659838520) (lf 1368103)) (node (lf 7315529803) (lf 102266661453870) (lf 7315529803) (lf 7315529803)) (node (lf 13577380161132323209296) (lf 1062954525352886292) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1140973575) (lf 3285391) (lf 8560199054298754662412) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 83567178874896) (lf 8707908145663846449220) (lf 8929061901273753084066)) (node (lf 12470512451469747699730) (lf 12080513088) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528440295481) (lf 1098983324385181746) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691192343) (lf 136350381572112) (lf 11408850980) (lf 3691192343)) (node (lf 67623924949019) (lf 1117002666804314128) (lf 67623924949019) (lf 67623924949019)) (node (lf 1843297) (lf 963883575726948416) (lf 1843297) (lf 1843297)) (node (lf 1056863) (lf 13960208464) (lf 1056863) (lf 1056863))) (node (node (lf 10478020867438799962132) (lf 113262784528430) (lf 7748479278952925855782) (lf 10478020867438799962132)) (node (lf 56630687899719) (lf 1008889885857677336) (lf 56630687899719) (lf 56630687899719)) (node (lf 15503777959) (lf 860280996443275272) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 7231871349203642138632) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3244363) (lf 1098955282677268492) (lf 1122313)) (node (lf 15637880999) (lf 136350381572160) (lf 127555697705016) (lf 15637880999)) (node (lf 100949364644900102929432590) (lf 963872580610506798) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880275) (lf 115461539381284) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389081661512728584) (lf 3473785) (lf 936830091722522644) (lf 10035389081661512728584)) (node (lf 1098979476296319124) (lf 85769423388688) (lf 8707908146763358076998) (lf 1098979476296319124)) (node (lf 12618104422856248672278) (lf 1117015864970772576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018089) (lf 936853738470637628) (lf 17249018089) (lf 17249018089))) (node (node (lf 13745439023113) (lf 107212584779800) (lf 882808885621522468) (lf 13745439023113)) (node (lf 35738222026781) (lf 136347495825424) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 8043708267617806041160) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 15570821224) (lf 2023615) (lf 2023615))) (node (node (lf 778273) (lf 107214867431482) (lf 127554489745446) (lf 778273)) (node (lf 8486430125394151096454) (lf 9150593950447406153752) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 1044940126038065160) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227941) (lf 8707664918298619166728) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 9002893888271801679880) (lf 1204363)) (node (lf 1318945) (lf 837769597188259894) (lf 127554758180906) (lf 1318945)) (node (lf 110514274869385) (lf 1008905283047260188) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 945832893937762316) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3473751) (lf 8707664920497642422284) (lf 2885787659)) (node (lf 1941693) (lf 113262784806990) (lf 8707800054874742849596) (lf 1941693)) (node (lf 62127843434569) (lf 119854284357678) (lf 62127843434569) (lf 62127843434569)) (node (lf 136905641205941) (lf 14966636582) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7748434236364146507923) (lf 13087703075) (lf 7674737328758622568468) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 123157382692880) (lf 9003074071839315427408) (lf 9076653869361651925142)) (node (lf 16711950537) (lf 1008906379606097974) (lf 16711950537) (lf 16711950537)) (node (lf 9298289549712696230074) (lf 1044942872669577284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6789122479188201341064) (lf 878304192388087836) (lf 1062958370958917668) (lf 6789122479188201341064)) (node (lf 532543) (lf 83570400280600) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 8265123247394833252438) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 7674476113383164837896) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 8560226073697495678984) (lf 4630814725)) (node (lf 303139) (lf 1135014320695902262) (lf 111062620389426) (lf 303139)) (node (lf 6107553867) (lf 1134992876326354972) (lf 6107553867) (lf 6107553867)) (node (lf 7449960495) (lf 882786897200971796) (lf 7449960495) (lf 7449960495))) (node (node (lf 1155085) (lf 3195235) (lf 7674728317161321299980) (lf 1155085)) (node (lf 11289920815357025861650) (lf 1117015865977405536) (lf 9002920942854914785348) (lf 11289920815357025861650)) (node (lf 123159329751240) (lf 102266661503034) (lf 123159329751240) (lf 123159329751240)) (node (lf 7986667575) (lf 846774592856358962) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537345173) (lf 107214866432016) (lf 891803990382395428) (lf 10537345173)) (node (lf 16711622839) (lf 109955995140112) (lf 16711622839) (lf 16711622839)) (node (lf 1126021967331868826) (lf 9298059835337991585850) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224719085) (lf 1044943972181205062) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111123) (lf 12080930862) (lf 16375513124) (lf 14698111123)) (node (lf 1614019) (lf 8264961083723387158552) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 111063492976714) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 747672307484622856) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 81373255860236) (lf 4765048839)) (node (lf 56628540137479) (lf 109955995164736) (lf 8707746009480191049784) (lf 56628540137479)) (node (lf 7315480589) (lf 117659824472110) (lf 7315480589) (lf 7315480589)) (node (lf 8255348851) (lf 105014769303588) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154239495) (lf 3482023) (lf 8560226075896518934540) (lf 3154239495)) (node (lf 103916265447603) (lf 981868287690473488) (lf 111063962566726) (lf 103916265447603)) (node (lf 16309248211) (lf 981894682009878600) (lf 16309248211) (lf 16309248211)) (node (lf 13872528070710259515496) (lf 882806688410271800) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838921751) (lf 878287699444989976) (lf 882803388063301668) (lf 5838921751)) (node (lf 103916399648939) (lf 113257214492688) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450596896) (lf 981902372551442496) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 974943) (lf 1044949469739343952) (lf 974943) (lf 974943))) (node (node (lf 88521223348365) (lf 119859854393390) (lf 7748515307749944885286) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 8043681219631762702360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 882810539452432392) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391773) (lf 6936741458422261956616) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852209157) (lf 3490125) (lf 7231871351402665394188) (lf 40133852209157)) (node (lf 1908873) (lf 138551552344128) (lf 7305793462074738245692) (lf 1908873)) (node (lf 131405666967751) (lf 1135009369000722478) (lf 131405666967751) (lf 131405666967751)) (node (lf 16309182643) (lf 778276) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 3219847) (lf 7231871355800711905300) (lf 1812111379)) (node (lf 31339772796967) (lf 100059182383120) (lf 8707800062571324244042) (lf 31339772796967)) (node (lf 14430036119) (lf 1135043457619820664) (lf 14430036119) (lf 14430036119)) (node (lf 2056315) (lf 14966816828) (lf 2056315) (lf 2056315))) (node (node (lf 31337759285257) (lf 963877532842246168) (lf 12616957988) (lf 31337759285257)) (node (lf 1423172670715281436) (lf 810733705034432536) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1876131) (lf 8043744296414825070664) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 15838576735) (lf 2105473) (lf 2105473))) (node (node (lf 188431) (lf 13087703104) (lf 9002839863767970807850) (lf 188431)) (node (lf 44535120453701) (lf 98966515859484) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 860268902083624972) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162407) (lf 7674674271766769500168) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p37480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1554248431d87520c72190c3a906410c8e1d4832286e70e9c1b9436d874e0db21b5c3a706d509b6123826c85ab092c16a42d984960b62270c3c509c10fe61e083f88a03154c280431b87520c6a18fc3a9063d0b7612582dc85af092c16b42db84960b6a149c24905250fee1e083fa87ef0f041fb43f387820fca1fac3c107e9113e1e1844e88a30f0c22845438aa2150a29fc5510a7d14f62a8853c8a8315442a0534387864d0a2b4c54f0ad150ce1e0943283df092c0f7538f87524e3a43bc04910ed51262d686aaa88f0614a22c8b30fab23d43ea47e98fd20812a21c03d0791203e01e8103025a203c1e454418b061aaa450c8b9114120c647a8830a87f06e40f2543d8d1650ee1e4886111d550e60809418a86f1f3c47545d58baa173437e543583864dcaa19c0730bae0feaa18c24b0e261c3416e43c9876e0f22a17c5470f261572a16c7110e9150ae11283772853069c0eb5427844e22ec0eb87e590ae1f92a09c23328255096389836c8ac3151c2b054238752059418d5421916623ce47a88f2a83f4034a0ecfb903a63e8a86dc45b08ce436aa0dc7670ede1d12a0cc3b7007a04ac40783c8a82350444dc5417836e03340f2541581962b92a09c5470f2615749d983b0a82329e41bb8a58a81f0f0c30e859286df0e9c1b7540d840e083c0cf540b8c0e027c2ba8289118a20564248814a813501c11a820f03d117462ea85d10ef90af612282bca80f08d40cf53678e260dba467c8cf0f6f22b43db4817a6ce205aa02c0d90561500e2e18667061215d413187ad11890dc61d38370a8030e9c3898370a7ff06e40f553fd8b3617aa9fdc243013e0a2a9fcd0d52182116c87653f7881e166c1e453f588c6116495c4ba5974a4fd4658832d19754fd6193832b19b12e965d98ba506522ea29f9c7830e654fc622e92d2a7df090c054828a90c322b443048ef820600ec9c38893a6fe04aa3e7c8ad0f9d094e11f889311ae1fe4129480f90c61f4642487d08f8315e42bd871e82b712ec118878f0a8e18ec1d280d9069222bc45a890d11be1f9c40b890b0f8223749f682b101ea03dc32a86570506170402a809f005a181c2cb828b1026203c45688ef0f522304401800b0aea098c0ad86b9040a1d8c0d086ff06e14fb631d83a501b20aba9f5c787075d157e2a3878f0976157a3a7c0cd0e9e01ac01453e98b3e4f9e0188250a7cb168c3038243013e4e5414493e390161fca9f0d3bf0f2a1df29efc0a90511208e47e8822a7bb4f742d385a325b54f768c9859f23294f6e2c986910c654f6608e84e0861b0e8c18653d78f6a216a9d8c39f27614f56058844ca7a706ec0db844ca7a3212c9e7c90d102d4f362a3855f03aa4f2e45887df92061f7a9e4c657278f4d9c44053bf8e1e1c342c952ff8162113a870d0e1258e4efc95b50e1a5fe117422d90e0a5ff4bfc23390d2a78b07ec07a53c38e221d2a9e0c1a90a694efe22f845b217d4ef6058845089bf1c5426f853ea7770e643a653b9a02a41042338f9ea76f437498b846725854ed62a382332762157c9d9c853116f22e445b53b184660eca9d7c70b03660d6a9d6c551074e1c743be53ab80960f429d4c69b0e9107be33f811d05b107b60f6820703dd4e9e080812ca74b167412953a38b8a017c1f153a184a24e7e042939d8fea1ed647f87b4a7370104068539990b20f229cbc79f10b1093e11f824ea72b08fc01b8254a72705d4095485d90ba234e47788d2a7231cb434647ab90c21eac3fd82508f4f1e9c474868ca71f1b3c0b8831ea71702b49c5538d88e2130a43ac87511fa1fca9c5c017001e02ac04b8193031a08729c4c10302594e1e2d38254a70b089c102855d0fce24344575383877a198408184d8a70304b49bfc7f90f9b235c3e646eb8dd61bbc3be537d80920f429bdc1590d6606249bcc6e726ef1f6445c88f8a6eb0e8c0ab86b5061e1b9c417890d11e14dce388853ea6e310d42ff936f8dda1bdc3be536d8786187405d844ea6c70efc9b153378e360db2088c56f0bd1043e088810f04391d3e0ed81df019a087408793368e9b1d343b2874ea66f091c068802903b6077c99b534984960ba49a4480982ca0ce40cf448f8aaa123a3d6c7ad10114dae403886b915a21aa9b4c7630cae242c9b3c90d11b1219647e88748f3f1e7c4325365806200bc9b290f8a2a7181c3029152a6cb13b49b2480b91fa202a9b2c0310066463a9b1c42907a14d7e3d38892919316fc1f048918bd61e8e3d188c890ef16bc9af48298f4e20a2433c7a310cd209643b88ef1121200640088ff10494d8647f8800a6bf0efc21583d0a6bb0a748bb535b8f121b8a3ffc8fd0ffd20de3ff88fd106d209e413935991de203a9abc0f926ab22d49a9c8df0f8105ae0b5816f00514d460b6816900514d3e0b1816100514d3638881bb0a7d1ec606c80f687630e7c1d847af8c7612bc3c7854901b208c42af88af116a1ec43d788a50f82237429a80f508be19529a5c2e102260b629a4c1130cea0b629a3c209041e07aa9a2d25b08ba49b29a1c1b7037611423b5c76b0ed20f041e18492a683082c10881eaa16f4a9423390b684a308fc128533f8eda1d940dc836ea67b36242588b54a67712a4256849716b94ce6035933780de087299ad335266e00b40189054a66f4cd47d580371f254cd6017803500763e52999c233075d) (ReplayFast.packedGroup 6 0x19e43be54f78c860abaa7ac5eb29e71e8c3fa461b8c360a4aa76c71b06e153963c88cd898475394a768cff0f2e33ec5918c230196088c4558c6501b203d43de87df19b21e44a7394e919921884389874aa9e31e74a77c7f304a153b667d8b231846032c111878329d718ac63294e981b218ec9ed54e7834e0ddc0ec549186fa5242a2cd45901e953965918c2319ee33ec06582230abe22d49a980f501b23192a57c37b295d538e06c80f4a9c31e142b054df8e2653763cb874aa96b0df4a5a54db85064fb2a6cc1a729af1c1c1ae54d58f0e534e1d894d18e6a5236474884c8277220423a843d087e33cc388948c826304ec0988028915733ec45584b31645533e44e84f891572c8c455839919b208bc1ba8cfb290233fc315885111ba1e0c32a863b18c953361178cd8a997020407b54c9846651daa2fd45f0ca9527e118808128f31584a228188a8c3095c1928321174922ae67d8b23115633dca3084b90a263392a30cc230446527c4558cf70f2e0dd466c948310a61f0c06580f928c215a4289823919ca02045d948ab99f622aca3c8c22a98f08449b954c58faa1efaa61c1fb294553063fe8862a97f4d542b054bd842e067aa5dc70b087e14d2a5cc3af28ce0622a5bd35106415186a4188530f861e4411294610196528c06d8ceb097a339404085171765527e67f8c2319b22c8c6328cfb09660dd431d87870c56527aa5ac225295952ce38e8542a9631afc0af84f8a95f069c11388b10fbe032c0ec54ad897651daa55c321197552a60b2831ea8e718e4a3954a781b2528aa52c04701a1528e1d8947f01e9528631d949fa9065276a348654a9371cd43f2c7e51211526626f93bca92f06cc29a549582ca0c82a27d44f0ac14f169e281d8a92705640c454918f0e0ec22a0c43d0a81523e11b8568a91b06ec2a0548b8c7211d2a44c5d707f1521e0d487050a6952164398906915712ec59146598fb622aa329c6590eaa194aa41c225290151e61ba822728f152063c883b0a8ff1f0c429547d8f260ec2a3dc79d0f9204aaa3cccd928ef1e4c1d89475a7661582a39c0db08e951c69a980f6a8df237432b53cb83b24f2c2b0546d8e221502a35c63907aa11daa34c85511c5519e3ec8852a8cb0f5420a546381a603daa30c495019603e2a2fc56128bb22dc470545ba79a03daa2cc8810f75515e32182b0a8ab03dc9e68656a6bf4d7c42f54538e0a14caa28c45d2315513e39a944d91d222c2a1ec55f28174d5407b540591d21cd2a01c8610fd5205640a87eca7ef1ea445753f180c6019410e53eb80161faa9abc4bb26ae157a9efc20511814f6e07a8655279b1f1447153c18b4a50f29dac0db01ed4ea63c2855ca74f237432a4845908a22ea9d2c11d0cfe0b6a9d0c7330b3e1cd20adc3a702b51d3e023874ea73316949cc53878486502a9c2c5b127b54dd62a39384a6670904a014917844e4f3248ac0312741244e19593749223169c9c8490f873e4ed2486c45f27e1242e01993f692070e94a024901873e4faa477c23f11dd23fe30593de91fb15249e048c98772232247ac03b270d237e2d38250917308fc9d248ad807a4e9a454c7952751093611f824c87670e7c1d942af874a0aba145c24305150a261218288888b0eec22247b1845e1ec21eec3b907b90f8e1dc83e2861f0e8c18742638482098a130c24104c10ac61d282b0855b0e9415642b3874a0aca160c24505810afe12282be90af0e7c99943af873e0eba1d6c39f07590eae1cf83aa89af0ef426b43df87720f7a1f0c3b907c10f961dc83e489a70ef426944d5877a135229ac5490a6911d62a684748a63152429847c790ae1f1a42ac85710a9211642b88449043215c41047db90ae1f6a3e2c8570f89081645c82048fc722e43f1487f917221fa444c8b9111121ce45c88a88f8722e43e14849917221ca3ecc8b90fb11ff642487fc8f7321243dc482d909220b2005c8ad00152256456889480c3237c03048dd91be2372443c8df110d207646f881c913b23d444e487191ea21c2086c903021923a64818900914f240c453487d920621f241fc903107d22f648688bc8f5324343d448a5921a229244cc90d113122064868880907b243441e482f921a20ba46bc8d711d1211e46b88469077235c41d483991fe20e23f7c8fd0fdd1e7647e879c911b23f4446476392261d8a462c9170ec5230e4878762918324543b148bf92221d8a45ec90b0ec515d646085748fe322fc2ba47ef917a15d23f6c8c50ae91fae4618574840b1fbc10247e78fda08123e3c7f104091ece3f582048f531f9c102410d8f8e0432030c7b300c1002e3d4800a8f4b1e9400547a18f42002a3cec79d0015095611f859f04a90d6e1d0835a86bb0e841ae45338a9214ca27bc54b09ed13e62a584f888ef153423b44d9877a13622aec5470ab915662a385588ab7151c2ad54358aa250d2a17c233285d50961d39424a6e715449b9540f8492503a9b3c3a726cd157e118855ea7631e4c9d853ef8c164fba9e9c3c327a54f561e193d4a7b319fc9ec53bd87864ef2a25c5a327294ebe1d093aea5ff0f0c97f53a387724e8a9d5c3bf27554df61df937c89bf154426f536380924d8a99bc3a7266d124e2aa849287a30efc1e8453b8aa214ea229c3c308a511361e1844c88970f0c225534b84964d2a246c5550919122e2aa848a8923)) (q (ReplayFast.packedGroup 6 0x57442288eaf014239f476384091eed3b1e11f805707720e9c1d482dd1d8e1e7c3ce83e30206040427a84e11d95575e2d38f8caba70e9c1498e291c2a372470195d30812015c22788b908e21fcc3cf88c8abab136444a87fa9d8f1fccab94eaf9c8a3ca47578de71ce23b1c1dc8243013e015c08095372ae5574e7148dff1c2a382c70c8dc91c0638241dc82450202015c05495c9917254de00587faa677125410d877b2b9a12443b6820d2b920f342b48d79aa6e4cec6bc849d16a557463b982132b9f138c29f55c987a213b4ae455cd8752572e2eb807304d957267268e7d04e6572408181011ece56dc76655c9ab9210c46f855c99eee4dfc1378ee8a6ff00ec0bf937eab8f18449de55c5812e570e00b80d0ab8311e49b655bf99d609421eec5bf07b956f603483f88d0f1fe446b8686ab7731a41958b98ab731f343fc95729227198c01d82510fe6208c08082bd0ff2235c477868d0d161e0448955b7874e0ea4adac11d0cfe0b72ad9c6110c6510ce21995b1808a0f42ad7c29d05f556b62d7842f26f956ae469862c8007000c002828b104e0afa686cd6f06563432ad4c12b286e1a2aad3c67505ad332e1bb8ccaab4b0d2cad1c60727f556861d481992b3f1bd41a34c179832305c1bc8c24a6ff04ac9bf88b8ab3b10242df805707c5566e01d9588ab331db43bb959789d61bf2acac4010b7e4ff2aa5c03f2a95564e2e583f8ab230ea4ac7ccb317560c9c666558d8d16562e46b87f8ab1304acac3c7cd0ff20942ac2c5a70cc6560e345958191da55fe3fe8250aafb18ec32a557b87421c1c45e5579999a0de466054a38f2208bca5154f98cfa53e2abbc7070e6955d6166811f0ce60bdaab9c03b049955c6065822303b155be2da937caadb1acc36f556b8c7612e432b54fb81c253eaa8bc23101b6545c2b05569810e559e9ce8250aacb1acc0ac878b045a06143e987d50fb2226445988f909f2158437383d3092a176c21d5563838a1c7429f544d8f0a5132ab0c2391425557ea3f83b2aabb069c383835aaab70e3ca0055598d9a0c8aaabc43f09324beaaaac7932aa708c425b8560aaa3056435984f6aa9f1ff43f6554d856a1a0c17c554b8b520f22a4dc37b293555269a88029058a0c7a9fcc32b27f1551e19581570d6a0c3aaa2c1710a01550e35986e2a7f3055ca3c490d836a079208dd3f9121a4ae42339306822f046c08b821caa83124c25f54798f1608b4a3c54d38f0e1c14a69553f874e06e410e4d9b83720dc2441c08111052dd65ba8db116ee12946ce4b7596ea12ec2538d9a96eb2dd42518b60aa03057ca80553d8bfe0a02a9dc83f1099542e1c8950aa8fb08cca3e54978e16525aa9cc755076154de24c84b109522d32a9ac4950f4a54c6a988b75095e2ddaa99c1b926cd54c625884b31b6154be11793ed0f224f3c42583b2aa5b088c3c180cb1975543645e950ca78b088c3e187e3278954ae06582232a4f12c4a93552981b6088c2529527a9c254969aa80f4aa47057c35f8205106a0c3250aca1501e94fde2a3815927ee1582a90c5b10d55547e02a8262aa3b02040c4551b8e0a1cd2a8cc043012d545e23a88871169545608982d4a89b1574a268732aa2713842794ce584523392a27c785289d544626d876f0a7d543e1e283c30a79541e0dc81e8aa031afc18654cf8032053a442d4cf110953fe3e3888aa9d701dc07b54e58422123a3f2c7e503b1535e41f8818a937069c383949b03b153363ea87b2a74f22d43ad93a6a8b301542e093ea99ff0a2c02a8cfb8016204a67bc04327e200a266cd44d0ab92c8e3ea884f076504ee591813b096633ea632c4f10e99308e0dd81ea94271e5c2b448aba8b211d209dcc65142633fc4558b231846336411780bf02761e9467b8793297e538a509ccfb19b21e1c45580bf164608bca7548ab99f6308c09d8b2311561e9467b8cd914263192a60c8a7116122ae67f88ab19f53326439853491573364591822f184622aca808cf7046e53fc9ff8cc8a9770ec4a30c1d90fc6214a679c0db01e933aea6083c899cb18e406d93da997718aca7447a58f2e523a0aac899115e15820a9c15502a60af441487a49433069c50c4bb3836a06dc0144a1986f6535a441c157031104ee59194cd19f653946328cfb1846541c5918cd9110604ea50ad3530fcd220e31d80d9074a22ac50c8a15017e033c06682a127b603d431587bb26a633fc9e788510f2e4f0c3a58903076633cc3b786ff04ae0c942a488bd060652dc65d413baa0e2c8c611823719f604ec67584bd19ca336431d83a5115607b49a393ff03d6048466481bb19e615243858517176602043d887bf0f761f549e788bd0316240c3569460827718ec06c813b017e220a09dd3db01ea18ac3dd813b19fd220e45593ff03d633240d081bb19e653f4a5d88a71105543646c8654a98b531407b550b83725002a84c1b5026e07a2a83ccf719f62c8c1188c2318ca036466c8a13017e52ae07a8a17a6a622d42af4a1391564d1c31d83a50f1e08c42a388ab142e284c2af890f28ee22bc0ad8325279e33249f68903069e095c45e86ad060652aa3d7c1b30e161ebaa82c7670ede1d2aa81c2930549540667d878f164608c44558a171426319466c85611176056c42a8cc906f251f2a7fc7910c561c1c1bc94d28d8f1b1c3be54fd887e53ee3218474a9f3) (q (ReplayFast.packedGroup 6 0x375e74d89131bae500c1284dd78fea1e8c74d95cd12263c142df86830752375c2f584091bbe5686033827504da15dc2c085830c660e54acac2fb1e520bd26ebcdd71d35564674d89132b9a57dc74d89131cfa14941f195e312263c9c2d886a71d3657344898f050b7e08fc31083a9049e1fcc3fd87f510161e7c3db87a30bd617a43c486330b021844309826d1e163a9c027806711fe0f846ef863b08e600c472f8084a873042c3ce5403806257d2794c3a707523b5e08982dc9da3010c0cb8ecb886e025a731c1592a8639869bb81849cbf55f440b89029c5f1a8437e45258a4a399c72f8e2f0a3a14947338e5f1c5e1bd42928e671cbe38bc36995cd1cd63a0c2008e632b22147c1388e6b1cce3a0c2008e632b2216fc6e8843b00ae5654463879f07c211c42624e2f875238bc5d283471cc538beae68e6b1cce3a0c20095ff1cc205d4a1c84ef1c5d397eae68e6b1d061004aff8e6107523a2476b813b0db6398c1a38175033250e47174525ab9a1db43bb85251cbe3cf47828f45076e00fc76886fd04ea3b2c6f14ed1ab9a57fc76183a902761b6c7708275068e06646f181751c82103ca1c4e5fabfe397caf38ed11dae3ca40ba803f04a21fec3e788610792100c6fb81971ca604040954f2987522e941a38eea9daf1db43bb826f0df9376601f8dd904a13ae602b80869bb737f436d8dda9cbf1db43bb8f1d1e4e397c6ef82751dba1bf473bc6db02751496ae68e770a4a00ecae683b71d723cf476595cd2bd53ae675c8401080657b275cc03b2b7d36ee01d817f2ad1149634183e3280636ecaf28f2908063b5c72995a11dd6149414c8eb88a4b149414f8f009e531a0c6dd95cd1e7a39042078f291d565684ae68ee10a4a0a7c77a4525874e0ea41a58cbf195e33041948327027614945d34f2985363abc70a845d1e515796ae695ed2bca57aaaf6c2711bed5796af39403ab9a39de7828f1d2bea397e2df83a90062102402b82510ff61fd43db87a3010e17ac0ba86d3174a0d1c76e4de78b121aaa6ddd5ff2b9a57ecaf38ed087c70f8cae68dbb1e0a3c7473385bf04e2377c204803104a21fd43d185eb1baf1b6c1378edc9b770f8cae68dd70cc63ddc6dd8e6b2bca57347a0845b2bde379c3038eaf1d5536ee7bb8dbb1d0e00fc76b8dfb04ea3bbc12886db1bb31fd43d195949b773ddc33195e704e237442df8245076e116c7388eaf1cbe181c6dd87ea9baf0f8c7bb83b72b9a375c7358ec31e8208fc01f95b71e62198412887f30ff61fe443088d712161a34af686270fdd375e2008dd91bae578c7434dd7ab6e10042df83b7074e0ea4af38e770cc2375c13685810b060b7400f8113052638bc72f803d0486181ca0183c89baf10041db83a70752013c00b801900ce0b746e8858912160a4c42c8e5f0486375aaf3c03f2be13b0631287ee87c757341d383a907c657ccafc8dd91d82006403382dd0cea3c9c7a28dfd1d123e3c01988ab04a13b06afe8dd92b9a0e9c1d4826d0b060b740898ec11e4e3c147338e3d05c6093c01d8edd0ff61edc1388ddf2833015c0bf80869d830e9c1d4826d0b060b7408980fb1d823a2471782e32832398c0bf95e69d8300fc67588b89bb357347608dd91d8557f6ae695fb2bfa57fc6ecce611da600fc12888ab04e23762affc3a707520b5c16a8583003209b2afec3a707523c9cad38ec0abf70e9c1d48ec32b4e3d12afcd5cd2bef57dc78284092be957deae68401081e57aaaf9c3a707523c747418f8d1f163b4401f867505ae0b74174801101f6007c72982510ff61f3c09684670392034471443e387c63ddaaf4c0af05250f8e1f195e92be657d61388dde9bcf09c46f355f3807e57341388de32be31004adf55ef807e0edcaf682452aff55fc3f655edab9a0ea42dc85bf04da019c6f155eb84e2378aaf4c3e32bcf09c46e843e3ab9a0f8c7828e6b2bcb103caf1c03f2b7d0f8e1f18e7c9b7700cc2048861079122ae019846108ce116c45543e38b7e102402b83b92b9a1dec10d839d00623b5c6dd8f2304a20f8c3f987fb0fea3a9c3cf87b70f463abc46480850bd2124c2538f0f098a578628984c29daf00c41dc8ecb8f56242a455c5bf0812015c3f987fb0fea1e7c3db87a31192021c04285e90452036c32588aa9d5f0e9c333c61d01760a4a1f1c5bf00ae091430382510fe61fec3fa879f0fde1edc3d188c907c619b43358667010e17a42f586392aa21e2445088c09baf16fc1dc95e092273a6cae68eaf0b2a16bc2da85b3075215dc1368067074e15e400b82930af6006416e8dd7009e244c7658f3692273a0c7c68ed109c613b47b689131ca53b2e1d382931d6639f412184090b7e0ee40188ecb1dae3e3c27186071eea0944336954e9d97090c2df83b91d9622e43f995e18f3e1fbc464860b0c0e11c42278f4e9d97198c33084e31d95375e6fe8dfb1bc637dc6e88dd71bb2181c1dc85bf047e198c3f787f3049d577ea7985e8abbb181c3f755db806200bc71755d98b02113aa7ac1030cc2135a99dc59d29ea22e2763c03111713abe74d933b1d5e3b1c1e855d38a9a038410255d195a60ca456b4ec788523d5a757d5cd074e0ea4006800f002200ac025804500920f3413685810b0616e42e682dd2ba63cdc7578e531c8e3734717859d0812015c12887f30f3e4e341f04eaf9be20e9c1d482dd0526) (ReplayFast.packedGroup 6 0xa4a004c009057d3abe75795e91c8a116c72b4f2390aa23ea46ac8d711a920b615f882d0fd93c2e3c686e311f63bc642a83b29dd71e341d94ee7874e0ea46578cb106ee305232cc6591cf938563ce87c89bb711e42614dc78ffe098232cc6590b523c5a32cd5b7074e0ea432c8ddb1e2e00fc6e38e1d1bfe040c70a8e2d0cea3c9c16e8e0d0022006412887fb0f9e218409583c902ea05fc1fe80971b9138566ed953c9b8f56dc70a8ee71eda3bac0818dc7007e094479187fb0f9e2184095812d079205d40bf81c907fa396c6fb4eebab6e3db4081803f074e0ea47c686751e4e0b747758011003209443fd87cf10c204ac1e4817502fe0ff404b8df69dcf3b9c3698f0b1e7a00fc1d383a904a21fec3e78861025604b41e4817503920ff47538e5b05ba19d46fe817f0df63bc2785c03f074e0ea412887fb0ff21f3c46b868b0cb63c2c16e55ef8ffa23d2773c03f2b6e0ea413e95ef0d0609443fd87cf2be207249c4812f1dce05d45d295f387260beaaf8c683074e0ea475395af05a957be01f83a707523cf412887fb0f9e218409683c903920ff475382dd2b8b160c2bd85fe9cb70104ae24e3984fa38e270ad5b71c9600fc14e8e3b04a21fe446b95ef1cb619844888e14abdf0e9c1d4867505ba007c00880d1041a084c0f44f3d81f63cf2a9ec6832b6e13ca9fec54b09ad3c8e7918250a72316ac2ff4f27874e0ea433a82e305ad3c8e3308103077a0f8c120839d0fe61fec3fc888d0f9e235c26b84d9271204ac345868d0d66056438281a904421e04373937b11f2015443982050f3a029429a4f1d80aa05fc0414ef38cc24e42708c4f907a612426edc659074e0ea49a48f292a2a196c1728ddb1c22093c3fc88d71de63c9c15089111e453c4e303862c9bb700fcac08e2307520e9ca8a82e51e524d246ed8f131e3a09fc7804b9586520cb45ca4f1d8cb62444150827f1f153c4e13f8f8c9bb70ea4794865b2692376c3458f849bbf18ac9ed4ddb87520e9ca8a803f04a21fec43082e11e5215ec2c183c907fa1b4c1f182572a79196615a83e304820e9c1d485c11bbe0edc01f865926923ca4a8a865b05c222e43f987fb0ff21fd43ff87ef0f6e218446b87a31e3a3c4c6ed8055081e02141318261010e4ff42f484b32be208a43c494e89e273c4c1e44ddb9bfa376c3454f1d9c5a38f47064f1388163c4c20082a12bde3c7436d93931dc13c761f185c11e3a179aaf7cf45272701a47684f1d8d1618947c74f139ec63b9471ec6db0d1519666ef86591bfe00fc1db8e3d1b9a3b7648595ef10c538f61d3820d04260ea40208e3d1cb619d416e82d7003e0b9c0f480d09c7b56dc725866111f938561508e5691fb010401f88b90ff61fe443088d707921a2c1fe84010db6390471c8069033a025a32ccddf007e0edc1f185c12b6e09041d383a911721fcc3fd87f90f9e218446b8e3d12160f241fe840b0802385432c8deb1e620104034809702ea06740958ee701f61b6c16e865b0d15196644681030cc24e2409587ef09ae1364345868d04420564220870511fa1b6c32c81889c2b22341f182411c3a372470d8e150206198403487ef09ae136427a844107ea11e470c4e3d807e22e43fd88610f9e0edcadb83a7075238f470e8e2d020619d448583c902560b746e483fd02ea3ac60088019012d38f601f88b90ff61f3c71e82972b6e0e9c1d48eb11d76040c33a812d1dba0b7271ec03f11721fec3e78e3d1e163c72787c43709913c2e07d812d1dbb07247534e3d8ff61f3c1f185c1074e0ea4081812d039238f4765c2dd1d4f004400f80d09c7b196c33a83b707c609043f9888d0fde1364303860b0a523e3cae38f529bbf56dc78983bd1c220f8c2e08241074e0ea46ef82d52a2a0b5c07d801f1c7a196c2c4803b052622e475387f3111a1fbc26c86070c1614a479195c71e15377e12795b71e260ef470883e30b8209041d383a90fe61fec3fc87f50f9e235c3d195f31bbe01041508f231dba193c78782971d4e181c3f7865b1e520b7471e80fb003200ec09581751d953b7679195b71e260f8c2e083a7075217a42f383fd1dba3c9c17486751c7a0b7401d8019020601049c98096abe73844af982a11e4557a61d386132bd157ce03b87f911ae38442ed95f29dbb56dc78986db0cc23b7416f89111de557ceadb8f1307c6095c140829d05c63bcc7938661122157c63fa87a30ff61edc04280870bd217ac06c822902ae0cac32786b501ea0c3441887beabdf1ff445c55ed882216fc02b85e9010a129c1f055eb8ffa093aaf3c4091d7157962df864f080a17a2467c085119e17a2001c34b0005578e7048eaf1c31576e2df85e8ab9b019c76855bfa73a55ca796c03b2bb6373274dc403081a3cb21f1ce9b04e60f8aad0cd070656354aac8c58905254f5e37985fe9e7b040c78ec3a7075256dc16e86751ee921ae01983c927ae02123f5c86b0fd5399e464879f1baf21641e448698f4e21a240ac60b102a4fba489c0c50f390f8e48983e31bae16742cd8e669baf3c742d48e8287c7244c74d8e7d07c6375c78e4f0590621eca6ebc03f2b9a3cf412887fb10c209c46fb8403079114962c0863287c73a6c4898e7d0a4a0f8cac88dd7076e00fc12887fb10c2242c7825403910e227a782c3e31cfa149434183a92b4200fc12887fb10c257346f184010791)))) (q (q (ReplayFast.packedGroup 6 0x17042df96489dab15442aa823f0b3a53bc76a860108953e4600f814e9dab0ef440587ef27f619b433083491daa58e47c8565380aa2452a77c0370b3a53bab27d60f2c9d5946aa788b8ac9f11947ad561fac7a587c75b564d9f5a58f2aefd5df04a1592e089814e84c3170402a8260ac933d0ca198ea29cdf15c43454e5d9cba50cc737564784661e4c1d993b3285d58f6b1e8e50a9ff53fc23a54c3911211d27a3c5530aaa530a784ce9328663c22473c89111cd3a962a985551d4a50cc7a3564582260b6ab1ecf4d09da58f2b21c5530aaa17042df96419d3e50cc79d563fa8ba1952b1ec45d1e3558ee1a593eeac7319d408982e905b558de0208096ac6b15442aa93d4ac671b7c47988beac63017c2e283e0a86f1984a1b9388ac5f153c2aa8429098158b609084f2ac5710ec2935629a8421b9ab13c6d30a4d58962dc87ee90bf154c2aa96248f4f1e9c42f562580d2107c1fa5623885a56c2b10c5530aa21554226844b003e1624270561f8aa21554b0ec0bb0c3a114ab0dc67505b558662a985511c2d585e3538748a86f50dc3465615863e0c8416382670b25584e18f8ba4ac2304dc16d560f8a9e155426254f781c253daaf7ce1709e5530e2138dcaa9774f942b0548987321d2aa37cfeb07654f96a2e8656a06f1e441d64feba8de21427e4d48d0e653f061fa83f3001a3ebe2bb83d0919b235c4664e17878a4f62703ce172866381a7d6c5510aaa37be308844a9b9701a41fa48c38966032c111878306fa530ca5d48958d6605643c6832d0766213c3ea889d11e60624358c4f908121b9a320c71d038a0dc2309c37d06f62f1212ec66b0e0e0afa0e7c073291105761c5936682130cf41904061ac220184b07815d02121984022800f28961fcc44684d90a52114422f9032821300ac0ae960f0b4e0424b03823f0cc201141de88f511de1fcc3fd87f9111a1f3c46b84d909ae4e24346868b0a9205640e781cb0f021c143598735120a241c44e887309f214d4050800b00b237bc102415d82060426022804b1f710186022804b00c2040c7dc4061ac1e018433083cd008a012c015800d02123eac7da823f0b4e0284a7785810c020ef444687ef0f3a135c27a83db11290426b07804502120574b0895ef2c22169c022810902ba01843008661079a00ac1de889711da1fb426b868b0da609742df83db11ea16043f9879d014240dc9c8903484bb0f34006858109ea0fe4022902682bb08fc1218fd30c263f02084c045021208fc7e741098b3e180433083bd02ba04243f7415d808a1fcc47a8fce821300ac03085810cc20f34022800d077a223426b84f507f204243ce83db204d04260508fc9018a4e02030d61102ba0ad4015804b008a187430886010cc20ef411f85a700c2094408181090fe61fe46e78dcb1f7a3eb440587ef11ae24449f293fb0d1a1a2c32087070f021ac4461883f06b50576022804b2c22018408581031f5d01862d3800d005601141e686610c22187412887f911ae1a2c3468781047e18041de87f30fde22342c084d909ae152427a870507f23fac7f386bb047e027c9f2879d074a19040ae80df04ba0f6c03087629fd73fac815809f07b61e72b08c0451f9d583e022904eac1b168c1285381a702512a7b6c88d0f9122561fc8fb290573db444a882aac17074c9c456098e2214eab03c1d32c0b4e0412856038c22113ab00c61d08a157fe2cb95e529e60942afec5bf0812015c1f055fb8b82547a3d6c7ad0fd957d62df84090bd557a6208864f0bd1567e20488c88fa3225c3e8812aab0f224ca2555458ede1d9c35287469db31b3caa24ecd8af215dc23c83f71d5f005c2274e39806e00c47cd4e35851a07041b548ad82160afcaf48250897f11e425f4841a6c21fd23d5ce7d0cb23c5c42087ab1dfa3b342d4803f07c60ea412887fb0f9e38d445682ff1c9a040409581752b3e3ba271ac03f0b5209443fd87cf0fe61ff47668e4d0d4e208c1db8101025a13947b3866d057e0af41a5837b06ee3acc12c8c8c915b083410988ac8f570be4ac387ab1d9922b60f48ee68f573e141f183a70752198c4568e3b1d5e38d43d5834b1ca632bc17f8e38915b198c2d4803f07c60ea408088ad04a21fcc3fd87f910461f3c46b82bd02561a2c17f81750da60d1c76c48ad8202198c2d4803f115a0942ac3c5a9007e382c6ff8e0f1c5a04041288663115b1fcc3fd87f910461f3c46b82bf115a0dec34648419e2e39f432c95872bea0a747058dff108238b2afac5a9007e0a74afa55f98b5257de01f8250abeb0f8c7058dff1c1a040417f82510fe6208c15e866d09ca3872ac3ce7d1e2e16a401f8659053a382c6ff8101108238b4ac395f490830dd42d4803f07c60a7c715884104a123f63c683af1e461b8a420c66302020edc12087f30ff61fe441187cf11ae22b434686270fde170447e8840abeb0bb41d383a9025a04ac0e4817507361a6c1a355f18b4e198c12882bd2bd3208c3f955d388b638aaa9ed4910f52212aa6cc2252975210633182bd057e1a3434582ff0612536439486e711e6210247ec66302021fcc3fd87f910461f3c46b82bd057e22b4095868d0d160bfc184835304421e040ec86e711e61f823d5c5a9007e1eac2d483b7121623f46e64f6d821619b426c425baba6230212cc3e304820e9c12d82590fda1e743008f278132) (ReplayFast.packedGroup 6 0x5ba6b748526addb49c4931840124b15bae0818e06add3136c76c4e619cc21b8ab73c78b0ac1511e00f801901cd156ea23855aadcb4864207920482e305c419156e382be13daa13d4270ac158f6b1e8084adc30b7417b56df9f3e437c20790be910b0ffc8c84477910a11da691c32d064e348ab6ed56723595b6e19b82faadb310dc3d2520fa41e10049025567aace462ab6bc20f06455b560ab9658ada702143d0c7b50f415b4635984f8ad9f1e3c2b056cd8f1e1562b65d43308755b262078409230d3f2e7e5918b081e46b2b63c5bf26755ac6b589040ad8b0f2cb61c6a90b6d5336a668184ad831cb493d43e58b8a0f92b5fc10309ad5af627684e3226a040c99056bb80623b1c2048057273d5ae60c493770dc55ade0b88320ad6b16fc2f34dc79b8e1fca424c41710922382b59c031006e3e9aad5d0f11f4e102486752f7894233a290ac4032429414682892d708064bda3fbd5ab0fed5ac6963840325d15abe92c8fff0806498ab56c2252d570df448047e5914e21320f9c1a90fca546a0c5c35f05ed061e0c581f3030d5aa64189658ad4f05fc19756a59aa234541938be2ad4749f4802840f24bd52e611594b8ad43011404b51a7a32641d422e91a6ac531e2cb14569f838a0dcab4ed67923794de635a937911052dce5af849916e55a6e1159699875e3c8c373569799ae215c67a5695a05a414c200901ead2701c427f83f8ad231ad40ab93dead1f1e2cb46c22d0ac15a2e8e0919f0802464ab44c7b7102559c622f847490af08cc42b5465801e59c244cc3d528ca13e4437c89910dd5a1e0178fc4ad0b08ccb145683a88e1582b40c11305b159fe087814ea8eb102420792b290af1e4ca3a8856822f045c270567d828a0beab14d6290ac159ee35a86e6acf3463c22d91a4acef040c3ce5421a8421582b3ac8f311b559ceb39918908be41a2b39c46708b641aab38c017012d4c2e96d930b08ba43cab37c47b25fd59b603483f6acd7198c08082beacd31a143f74e9582023a52478c8f10dc51d3e123874ea7330edc9cc54e78062539a664c787199120b61de882c915b19b44565381806e4e02ac3c0372b0d20561dd8814aa47152ca9153f7845a4fda71ec5991c79562681f9588abd3165caf448ab8b4222aaa8bc4a52a2d397e31d8e5e9bb3166c6ec48838452220aa96c4b32a5952863c894a0a94f08bca53549f896e527ab27c5c72c9d40a62069028a04740fc8115667844e157276ec2311db93a4e2cd8e92ac1700d4b0555e58b2e5792a7ec0e129f9599611794e2a8d7127ca3554ad846252b2955c16d255504260b281089c7300fc71c555d86f65572a48c2252921308e11b8c22acc7089ca70490b876e242a47ac23f11e9215e3c98856a69b15449a65661880a102c8c3565f813e0a263038288acbb171c2e4877c886716bc219565b8b5e4df2b2cc6b50619595e0dd853ea5df16142be85fea08f411c20884052049411e9778407208d595603883f4aca3083c10481e6ac9f18342d58592ac93173c1fb560780da0872b02c4a9095a12ac5b952ab84ca0c8280ad2ab202a40fc2049588a02b4aac8119015080a406a955d605207e4aacac45605a0464042955d03f08224aaaac4d029258940fe206903eaacf10042059196a07f103c20192e6a053104420392b0a04740a481f8401204540a620583ff2051539eab38082a95753e416d497f845606124bec97d12fe164aa0cc225045e08ac56653e3a50a116c94b4f4386ee307a795c37718393c2632285929dbb036425d94aa9d5b1e4c4874ea58ed21dc43a24cc98e0a546ca69890703e23322751c1a9044e076274cc22529cd2fde194832717ed3a5e3c595429d2b198c15e41558f1608b40aa95509d271004a214e8d85c60b62745c1032b35397633a86aa9c0f00ecb02429b853637962758f1a9bab550c44c88f085370a6c200859b2c9200f41e488630ffa094474048ff847e23d49f188fe88a700bca0c429b8536154c2aa8e5c85373a2c728829b09ce3a6214dc5db1d1639647038de51baa00c42ce823f2c860ef47468ea50cc23a4cb28860108a60a6c7954e939d16176c72c8e070aa61554a1982a11d1a3a9433083bd0bb63a2c72c8e071bca3754018859d047e590c75196510c0218142298e969d1b0ef47458e511d2613c47464e939bca37540188edc9d1b154c2aa8f089d173a2c6f28dd526fe3a4c1378e8c9d17040c0808f431d3219fc7454e939d2a0f046f28dd50062167412887f50f461fe446b87fb10c2153c2a9937f2b123a340ba8e9307fa149c36986f51d4a3ab43454e93ac86153c2a983c90bd63a4c369841b0a4d3d1e2ce937f000e36ea6f2cf471bc94f6601d96069e87154c2a880fb0206138474c4ead8aa6154433086631d324f64745429b8c161814756829b1e853cd601d82509d17154c2aa8e8a9dc713b47284ec5807604aa745cec528663a2a74cc5530aaa3a64a198f349bcb09c474a4dd58aa615546f294331ba93a362a985551dc650cc7464e078aa61554703561f8062587ab26c68d007e50eab24c4ef1ca158f63dc886cac3f0154ab455dd8b664df2229c5510aaa02c422948cd8d1623342f354ef8c0a1fba9abc23126ad3dce12185972bb920b6085866d1059396672c8e809dab19843454e59ac7a3decb26961f2c9e3964a778ed52c423dcaa77c5530aaa)) (q (ReplayFast.packedGroup 6 0x1184232845721795f96bf297e7afce118423290a0afcf429c2339258afcb49cc92f8463215951161169444a1b3436422c846325794366862845521b15f8e35382f8afc302dc1b28119038d5f7e1ff840b25255f7612797dbab161a3abecc18928ce0eaab66c7710eea1404107853e989b3134b66506ba0da1154835543b83825dda971c5a5007a50ec3475047a08e4c3c971840920755b36620849b188d58fe3c7963f2d995f5e35397d5872a59f2a34d4692ea13bc6bd3879104563bc447157d3858650927d2d46929013e767ce84011f495f46207840325f122561158894a8d351a4bd357cf869622b2be6d007201237648075179a2ee11748bc5435a86a580abe5c05f27d54e769ce824c99d757e42d4803f19d55f262d291c2af8f015402b913eaf8b167499857c38b42166c8e057c18b3a168c2d492d6af7f170499d57bd8cc61a32bd6c6610d195e861bb97ac895312a42558abaa9771e3ca5d56e5a4b23ffc20792709fd3446c2068fba9fcb5b947f08fe908163f92b72d6e508225e82bddd7bb201e401c205900aaf775eec208840f25015eee943840d25395ee61948bbcaf6f01542d18914af6b015c02a91eaaf6700ec7d857b1a56658c48f157298b424f72352c6a50b6d2e2e5c59728af375e6c25784ab1a9d3fae3c88feb29053136255849718995ebe21a82809a2b363c1948d14af5b069ca6c4d0986563422bd5c38b06e134de0d481a71a6d3986b76840b080a4952615c32b1cc12e065c08c2aaf5308ac1969750ae535ce4b9457898f1a5e241d94b81865a2e02690d6cf0bca4f925fbc5e50cad2efe119822b130528f65fb8d21065a2efa4bbc97714795d463c883b292ef5d441968976af4f1e4432a57a5ad9a5176a2e8652af4708ac0c14d1f9a3e0c9c5fa50cd88064332bd0c40d24115e7e0a582faaf3b1e3ca2f579b9aa212a46b447e1913a1f82bccd3b328f95e5e3b487752f2b1a7437e5615a8d252026a1c3372dee5852328c5e50ca1313e94b845525092e2eb9c822b044a2e2a617cc4f06f20df46174c4f9a860ddc6275793871a0dc2615cc2b064e2e3abc8c2dd05f12116b318845143134865fb8d20af1f2f341938d04947b28f44c64c33af1e0de41be8c32af1f31541bb8d48adc35b8417d4d2597fa0c9c692578d8b623972935c45d24d550861cc93c296971e2ca108e968ef32bb45a546178ef61de430b82932e8e02cc10e578b83f20d6a9e5c23101964f2abc4cf230dc9434e21f90d2af0f06a49fb578580be098abc1c4432a6d2cce0a581ec95df1e042ae4899810212e42f286b302b22262576caed15de0dec59957818c5655dabbfc69705f15d3e3c6974eaefb1e04a4d4aed86f20df45764d99893a3662bbdc22b04422bbabbcc60d0c655dde1c38370aeeb08cc2b042b385060acabb9c6310b255dc6474872eaedf12bc5a354efa9de1fcabb6c13b162a0cb4568576b962a04ec1948b10aed304f4a03576782420bdab70c3872dc15d963b88775070e5c36161970d06dd5d8e1ba812105f50f9602f83e4aba35d8cae8832d06562c9abb1cb4915ca0c9c5984bc98e0a1c1c5e456858f1a5a12bb0cb2506fa2baabafc2070ad15d763c68789168d5d6e1f78074aeb318ac64657578026008406843eb87d601d2ae1c00d2b855c76104832089335c7424c84a915015d56a79824eaea71004aed4b81970a0ca45c04bb7978a0ca45db575192ee0ca44b5574f8f0235b251eca79064e28f2ba6c387058638d2ba5c697058e0bd2a44c7710ed25222ba4d27d2156119c92e4275863e09d41915747816e5cd2ba2c157146d34b63c683ae987330e4696837b1ad930b61bc8c2cae87117488e544f8c56513aba0d71919ad5cfe3c5878d1ad15a663c69698ae7b015c48a4d2397820ca45ec4d0d9a463432b4dc78d2d354e7e018939f04995cee6a88d8f065a2f8ab9cc233044e08b45c25737a5565522b80c54b2e015cd630b8292915722ac76357338b9e0fcab98c01b002e0034132935100e95cbe315949aae5b35c461d837b1a5d5cae5f0832d1b1527fe4ff813b065a259ab94cbd7044230e2b93c32d17555c960a784f2ae471e343c88d8eae4316acb7a571f99fa0df4610571d953a125c5444cb58d6632d2b8dcbff06fa319ab8ccc2106ee331ab88c77b0ee21de43b49710ae2f17948259715a5e2100c9685713815a02ac10e57118ba209b2b81d34f2e0600a2b87c235027a0d04a0481e9011e02240da81b70052092c179415d85860574b86c20f063d5a7e124824b14d25a7c52046b1865a1ac2b85c15106454dd60d49374ae130f14ab18ab8ae0f59d437257059142214a512c325063925de4bb832b14495c0e099819e8ea70ce43a954b9846212942b049018b06162432446b182b21acc115878d06fa2404a5c884f113a23cc3584e6182ae1ad473056a9ad521ecab80c6b32af520b6122882cadff011c0a756fd834214fab7dc1b907125be6161836eadef091c125831cadeb171c2ff56f380624e7c7634f098c8e3c22297c52f08e95bc6165836ea88b51140c15377a6ee25fab77c6832a854aa62f292a8acf7092c1e2867f0b254b860288084a5530ca4b3d4753858e52a2374d19d08064642372c6e90ea61b92810d02125c2103c954455b844e2bba23bc22d02ae156a0afc0e102be11da66cccd92aed11de1ea86bf08ed) (q (ReplayFast.packedGroup 6 0x13ac2728b3730aa111c39f8bee891334d424486510a06145cc4446518a8e152469a84890a96367c2848bf3065a359a244c5490a96151c6af8d9f0912357c69a85490a8e19446b386e11b59194669a8d8511ee23746af87610a921d5c2a386511b593616c3786830ebe1d5c3714d5f8a063682370d86f0d061d7c0fb87570c9e1b8269ac4871a6a15242a585471b3e1e646d14d358a06121cc3785490a8e1bc46d74b6f8e6652346964b37891662142474671b0fa1242254c2970c81121e59b84870a92151c5b784a9095a3612254c5051a6912262828d84890f34d424a848709b65392243cd35166e12a410884892a22121a254c4471a6a2cdcc378547092a621c6af87710ce212441f384a9078661bc2c998710b6a61526afc4951a6a357c1f3849109b65b326afc54530de34d4b4d8495310e111c1e198770b2616d46af5877802615fc1e88d5ead3719cc29f820f042661dc3374d5f9a6a61bc2a284db0a7e083c10998770cde357c2d898549abf34d424a849107ce621c22383c3166e151c25485929a6b2cdc2a5854730f52fbe2d8863296cb0e4c0f44893aae600ec0808892966f140c24a8569047261bc341875f0a9207dc10087570a962cdc5b28d5f17de35fc28a80812d36368a59bc4950ad208e41038d35166d5a6e19696b8966f61bc341875f03ee08043ab854b16862b74289851509ca2d3c5b593732ac60cb459b969a9a6b12542b48207046e622c06584ad30de07dc3ab854b09d6144c272985526e6558c3108d83293634d2c45c54b15ea144c2568c42b11315242a58d5f065a2fbac3ac1c50e3a0dba7a8c40d080e3c1a791d88930ea3c7a370c3b31e461b826b4cb5309663622243c21b042e151424a877d1ad20f041f6848707ce151c2548f510e2935a628085370915347e68f8d68b113102c2088de0b0ab615478c569bad721044b4d58878c8e0fb42485871878616c4c384f51b0de16c42da98871ea21154792588788ae118478641bf837e00a2c42c211090e150ac41c77509214de619593789b43152c2a48da109662d92a68d4d1075d00860108592b1031f7c4269490b0ff122c246877530fb085c28054e58a7614f43b894e4a9670714a5947198f2e5d7ca3647158e2a1c642c9586f9f0e61bc2768e4f09c639fcc2e8f68b0df3c64230986eb0f72d9c2598da4b0f35bd42ff85cb092161de3ba84850a0161d62068df8895312a454358739d8e39fac38c6110b25387e2718e1eb0df3dfc23182a11c4961b6388986b8f2e1d22c34c03711bd619e2a685490152182c2224ded89c637b2c32c4ed1c9d618e01d88b8b0c30124068585f884e615e0219856a7330f743cf93989aff15242a585471afe144c6cf4f6d9eda4e22269c6610a92152c269585db0a6616e44b87fd11e961660588028b0af065c04b585588c23dfac24c0ef30910f762a6854b07b94d7e9af98538a92152c08184d4b0a31e7cace584f80ae0f7ac26c0b101a1612e40580a7051606ac3ce42bd8cda0af2c24c02d0109611e43698458ffa3b1a1d6c0e107595aa607f80fd02025aa2c21c667091d580605d9600b07f01ccc1f5841872e1d3299cd33904d948562079214b07b480c90484091fc15b2687590cb081210047d196a121811ba6c1e96c90dd160fe2eb83f6b07b3f447e284011f8d60eea7c82d6ab07169cac1467b8cf619dc3be58398b660f42337c6710cde1df259bcb6d06f22cdaa2bc0e128ad60de1969646b06b1794c19cbf70eba1b9a360c6c30d82164ac18c4b90f221ec49e6956ab05f0ecc0ff884f305b1f54a33582b8c76240abb9c62f2ee560a631c84a70ca9557e117955ea8ab08bc06d87910c72129ca2a58278d661b9aaafd55f01ed5b4642793b0aa3b0564b685467845254722fbd4672ea117c62f885f7277d608e3c484bb304622cc45a88f311ba1b7cc12c75d0cad608e11884bb0ac1608619693b080430084228581f8712366ab99c3f32e6660762e9877cb03759742ff58198972129c66e5817845e3e92b83c5e52e0e2fdac0ac63b17ed604e11783b0b0230e4c09e81ecaff3179431d97f92ad9205e31d82b1102e2fdac07c63b0caa205c1584bf78f122fda1d6c64329f60eb4158580d91e61efac05d55f01e95bb62f296ecb01305940cf4d5d9aba44b2c03c22f2f11601613f827d033d55d62c785912aea00a2036c06d0915600e2e585feb00318ec45e57ff8bca1b9abfec13f03d15fee33a82dcaddb5bb432b57f9acea195a036c3f900da123abfbc61908955e2e427884b106220f4bc5830cafeb1a6c3a64d218f1212d469057f18d4e1d3258ec7112fe20e5458e57f384de0c8abf8c7110e9a1a9c58e57ef817e0a92bf6c69d2fd70e543a6549d8f1a243a1d6c889103d0a6e14d8f7a825f1e44a4e83ac825316a47454005825e001409457e9847e0154a9bd53704995f0e2e393d6a1b316cc3194d5da22e100488f4d298782436261bcc371a520dec6ae4c3986f2314a617cc2f18715bb6b3a86de9cc35bb4730925d07fe499a78ec02f1e393bce2cf8ef2a8770a34a1d57ab8b525f0ab94c6212e515d3e3c5974eaef71c4cbd5573f84525deab6ac7892e7d5ade19596d48ea71b243a9566f8d9e5adaa99c6152cdd0e461c89532a9ff1534a7f4cbb896632ea0a9c15702a5592635382faa1c311fcb2450d98b9e164a85ed0e121b2) (ReplayFast.packedGroup 6 0x541e187a50e32268c0688a6b0196434a9e3c4a701b61174233948b278e60a2b73c8e10f8603caabbc37b2aed5b36107820903d15a6e20192ecace706eca875643a5a24064b20c409255d58d616e82f4ac5f1dc42495621846a04f40f45619858620d2b07d61b274a04649b955eb836a04d40f455e5895e18acbce418b83160bea8d3d673234d57561be8c169997332c60b55a98de21e6aad2ccc719ae33f41bc8856ab0311e4b01543f871a50faaa3c6cf0641544627d84f28d9f174c36795bca9cb0de4abb4f4f88ce11747a754c188ba3d2229bc53709e55236306860f0ef9351e1c981ec98731a7c2db4c31ae5a30e4618837d1a8d30e61bb8c389bcf15e46f3548387260be2a3dccb917620c9c66b545da64e11849875451af825eac8c985972321500e67a84b116414f963d183d89b4336848788da121be368423090c2a15749c423190aaa6ef073407f812c80130d2c004828a9ed706a47b5526b895e5e7292bc2312dcd492e3598159094e18e406d8475280613da924c4b32af948fea968b1482e31b3c0b851fd8bae09bc9c7826ca313119c8c49234a34702d423e844ca3134624276910a9d9b3b3423c83d1001a003caec83f6a313117c23291a3001e47f48c4523b8cc2560a8c4d18907a249ac9215189a312490a8fed1fd09d649328fed1a308be48fc05d91fd0772119491d93e50b5e458c92588f50b7e1fcc7b9866126ed48ee02b916324ae4dda8d1c4e328ba4924a2891a300ae13ac926925722c5468e91d8419234615e41e8800d08be16041fb8479247d51762329242a8a3468c2bc846527cb490cb118ff4a79710ac26451a3a3464dda9d9c0cb0009468e265810309d6468a9bbc4e3249149ae91f8ecd2475495e08183bd006a08fc47a938112261fca8d1c45f247e458c926924908a2198447a85292ba9462620c923aa14f51fc07950a58d665ffa782c1571e0a5ada7d6c223019653a27c4c37729053e0619394689ef7069c1bd81d89ed7089cb6794c10a653d6e3b9876d0e913d46af588ec8d8f16ac31945458a8a56922a9c5530d8d3d36a7c82dc9bbf1e0c6ef4f3b8af618ca791c4a71f493c6e33081032b5103e66868bf881e703cc0fa80f89dff1e24427885111e62374c1286e69dc70e8c0ab87c686df083c1b74ecf8f0e06a4a6c4eb78842124a74fc7172de13a0625893ca9cb31e0cbc04e51897651742af4e27a78e53f26fac1bb2786379615081ea9b8f18ec3c7855f09764f926d1cda321e6431c23090e2830f061c591c22b164537161df8d4102350af608582bc9b5f16741274dad9b5a51448d14dad88b2118c8c44da39b46118c233931e9b474b6c23292c89b43368423184672635368696b84652589367e30884509b2f4a1c940840524fd36562f985f90b2536163b7836e9aeb35d485090a708aa42926bacd7524b2116492b4d7588c649aa1afc46106bd357e2cd97c89aaf16342bf86329a83162c2be863295df15dc1fc485f8b0215e42ff48358d8a0c7a2aac2c5063515463c6815926ee609a2a7cbb303c9151640587f3289510ce120805502fe51ea1ecc5c10bd10d7e1e393b708c643b214dc22b045e2b820afc64302bd016602c8e808387090c04f879c80bb0904be5405986be3dec2ce805900ba0ff414d960f1eb6193c1508f8080bb01640e18f1b2c6a3d342a785552bba3e0422b805c86bf070c78d805910ee3d6c1af8f812c6a115c7a6435f83863c6c02c842f2bb90a6e02c81c31e3658d47a696430bd2231c468879f0ffa094476380011bea217c79d88c908e658bc7ad41c380b2153c2aa81c3098a3d6a0e1c5510aaa11549ea8f4c80b3070c6fa8e270aa215546ca8f1b10be3cec02c8f4d1f5a3e04a2587f50f4610cc2258f7b0af25794b118f5a80b3365478d80590b4e13ac7c440599c4e02840e18df51b2a3c6c42f8f3b006e08fc1288ee3053601647c4405d898e3d6a02ccd5f006e09443fc88d70ff61f3c3f9888d101602841dc823f1b8a153c2a285551aae002c9ec959b025a1a34ac1805f00ba016477f822103961ea43f48205115e20fc41a8aef2a8e57c4767955d2c324fbc7b58eb709ae0d7c1ec8d4085371fec42f8f3b077235d46ab800b00be361414d4d959c4e11747a684671b3d070e71380371b2e3e242d38d5f1b2a3d3412887fb10c2368478d81c30791368601b82510fe608fc2a885551f5a112cb10844d1f0218042bc8f6b001e11941de83d11eb61fbc21596431ef5367e7d68f809b2b365c7c485a71c4e02841dd8d9f006e08fc2a7855504a211743f987fb1e361e743db8d571ca239642d78da101de36547ad4da1810a0ff49d54d9f8aa6155402a80572c81365e7138d971e9a11746f24d979f5a3e042338de49b2b10ac2634d8584f23a7a0e1c3fd0aa6155420784031ef6070c79d4d7589e239426b3c5a72b025eb26abc1030202355a6afc6630cc2355e76796191ed534d625796ce97e716ccad94b378b3a3b1ca7995f4914f371c128475f844e5132370c55f27665d42244c1bb046e07a2243c0d914290806453889a83ef1224243986f0d061d7c2a681f704021d5c2a585030a26145c27585151aea365c6ab8be9065a5ae403b8f511e46070e2e583f2837f070c0df44898a96151c2a684871b2a1414244465180826162244c5472c0a35a2243d86f090e12243b48765092a))))) (q (q (q (ReplayFast.packedGroup 6 0x52c27986830a26140c54a8aaf15921acc3c485e50dbe23dc46e89ef2ad625720f9c0df03e62b044c782211596263c564895d0e3211cc19697510a26213cc168a9484bb03644f141f381be0974239837d044a0efc1e185130a06241c51581f30c42046c05f81d9034206a44b7950f147d07ce1be822503e6534c4b741f387860f140f99825147e52cc52c86b1149107ce1be8787044a0f0c4d581f2947f609455186b1156d28aec40847292df0f0c1e2896e920f11cc3c381c900460efc00a83c314561f8c48395770c42034408d4a2b88e60f0c74c89ab817e371212ec47306fa1e1c1128985157e0cb41d78853109a1f8c474825d14a25bc44a8425d877e0f0c1e294b3070e2ac49f1951a81bf037c4d5825c935b0deca1449ab8f0a089c2ae88bb10aa6252493c3c1078a28ac76c8a96899f0f041e297c884bb09741df83c5099e4b1c4af44cf84ba0efc1e284cf258e26e2267c22d01be1e1426787d511661572267c25d077e0f041e284cf1db21cbc963822d077e0f144d581592c5a0612267c977045a0efc1e284f30242052c0c281571335096e51480811275037e4c7871915961e2c116892704ba155c2a383b5077e0f041e284f30242052c4de8499116622c43ea889d0fbe26b40ea825b030a060c195802d147e27bc76c83a5155e149c9ba955107fa037406c80df099e5b4a38cc3c1078a05640ab871884b726b41e083c3078a2ae4b84950f0a76296c10782110ede1bfc3b883a10a02124c5578aa104b627ba4d6c1a10352543c55c44998f16599a12ec68304ba263c565822d0f16157445988f309321cbe196847289331e2c1e083c50dc63a5c35a871884bb09743c2868307860f14397853b08e65ce4a1788b3116222ec47988e910aa12644dc8ab706fa621224cc9ad12be126419686e2935b0df4b559885065a2602415c3c1078a271476c89da8ebf26e44c989ad136a12641d2870530011cbe34186ff0ebe1cbc530895e8e5f1a0c37f875f0f0a151c116855d115e298437f89b913260e9424c88bd0c7626d224cc3c1078a1acc35a978084b70564359864304b5097612e86832ce61e1424c898112561c14118855d116223a4397862b1311126609087850aae0f041e1822d0aba22cc45d88f310aa20ac24a910b042206e4246849916ea1414239832d1a5a550cc4c510b892a0e4c2ab83c1078607a41058473091a12642828b75065a550cc4b482b8f0a08b42ae88bb10aa22d49a98121072607b405f882b08e62564b3289ea90576084239425d84ba052c415499faee222c2415c01d0b160efc00a83c107864464893912121f233ac22d913707fa100420186c7012e3eea12ec683078a13bc4cf837505ce44c4885810b0ebe1c14415825c8ebf1d7ca26822d12bd267e88887850d060efc1e1899f2232449cc46895f135a08b4382855d116223a422d872eb11b0f0489083c3224e0efc88c87850d06089c2ae88b3116223cc474845b0e5e1d643828ab70dbe10041df911919d643e24cfc3c3078a52ccc468a61133d3c8e31c8f22b13b1e4c3c38ac09d9f0df4767589b9dba252ac4cc3791491209e3368826b12f252c2528a96949b1c1c3828a4cb12b52442395893874a278ac48c7910cad623e31d89e2a533117494c588d86f211cabedc0370b4e5f6c46f4fad89663eb2c45c0cb1db9622611281a903ad621638287870e6561f6050860b051561ee01b923ab0b30e944e0553baa76557210ac2150ef927ce4f98ed9140d5e1628a8a0cadcf1b1418e482782160d2c15f882727dd57560dc836aaaff0e8c1cf832ea9e308fc01b80a129e1332e11f85a30c0a55fa537ca6f138129feaea8cca94f3007400a809694eb1e149ba4a6f81b224da530c37d08e50dbe161831d06361dbc1b749d18c7627aa4d1c5c52f09250e3b787468e3328fc76c8aae88e71c64537847314ea00741df83c10a2e1454289963714f24bbcb8b8a608e3311cc05f8a7513a23b744a14473b0f611cc53f96e714de1e5c4a183c107866164065829f134607b438c934109261dc42778748b0f75b9c5378a75128600741df80150782432c86087190966437425e8a6108063e8c28b8096adcf250cb73823113a229d431d985930ef1884bce586f81b229ae11880f488e729ac2398a6f12865b9e25d8a74ad6302fc07a4a6b94d618842398a6f0f0a2744c2c80bf2d62250a535ca6b14e95ac606c9525846254942b04a6b88e629ac5374d418c765e72535c9d10c76250c532c23109765e72239c72108e629d46a0862b30b202fc24a986f134659cc53589d107864c1c21f8a65097a29d44a18a610f064924b5896e688e761bc4d182370e420f041e185690ed229d46a0848b0c564bcc532931708e64c1ac37ca7513a254b44a15859877e0f0c08d585584625e724b7c981296625bac12c3c3078a2914a598a84afff0f041e2815702b25f2e51a8ed915495f2649d8ed912954b9e4aa89450bca251c24f801d077e00541e084c725ce40541ea80970a12252abe0d31725865eb622d92faaf571e24aa1578193363b644d5560987860f14b04572d8c725e72a57d4af2cc55bc60658f7aad630efc1e092f308064b4a963c14b09e5434e16182f48e33144c4a18a6514ea129c00e857d077e161400a83c10986298438c8a7f1a8218acb5892e9258e025c20085230bfe4c6a38cc9430046) (ReplayFast.packedGroup 6 0xefc00a83c1012e35e437292e7202a22bc118897915222a144c78a29150222040ab86b50c72036c3d4852f117915762ae8472920f085c24946e5ad1e495c495455d892a15641e083c509323b641c8814f12ee0f041e28ed90f160efcbba88b311e61b9434184f3024215744b58989255225e22aec23307820f1476c878b2d0605440ab85010aba1ab4b4246e58dc61b9435a855c8fb308b4b4145598a0a12661c8814f01e2163c2be858b077e16141e0897d1552126429385590876176c4ed8dc71295156624a968f116a2374554878b0ab218844ed92491295156655483bf0786046c05f989b13b512661c88499086e149a251c4a32e59126603b80f115520e440a7858b0b0a15f42c7897d045a037cb048aa307820f0c257968f27f222d49a99557124e1234a31894a872303c428b851314f2144c2818a8325de241a0a7c0f101be2a94284898507820f1476c8a350656055cb048ab112a208a40a787d311061414544414f92a209742a49893105e1ea40a7965903660ad41c88a5081e3037c078851709321f6450644998932156425b84b512a915663c58559116623cc06f80f10fb212641fe878b0a2e0efc1e083c525de132480a819709e61a0cab685e514211f661df83c50d4e0514279449981e2037c24c87d9128a495c45a935313aa11ccb3280cb134e295450047d98a3603c224cc51b03ab251425d8a9081e3037c3ec80f112ce29644c296091302257c24c88b10fbe089c0d486a7077e0f1449580cb2c5a075252cc0f10fb2257c00e8023077e161400a83c10786144c4bc892b01a2032c08d93912d91053e4d8989312a206a412e87a881e31f640a787d5109e03c4239878d065a0eca0a7c0df029e056423986a7077e0f14196962d12fd26d61d083a5139121a62cc88691191053e0ac87d90d66037cb048027002a61640a78997141208844da8a59141a1e2c537937494b30efc1e284f30a261a0c50089c1135628424dac0df092a296450689b50a261a0c23989ff126e28043c680812d711f6606f8a5512ce27fc3ec84950f4a283452cc937097628423ecc15901be295452c8a0d0a2628043ec9467126d1f6650087d70fb2237447c8a110f1260d252cc159077e0f143c5822d16965a0c341962c94ab0efc1e286a7258d29361508a4989de07b2515c63b12c528761cc89f3854207b24dac027077e00541e287a52e4926ae3c497f881e30884114892e81bf03c406f8a1c8ebf12dc4a5472f896e25622aeca290bca28e2078c58f0afa037c355813b01e227042848a070a96145c506875f0e5e1e04c2c89b5132e089c4d5855c936b0efc1e2813f09e526ae45788bd12df18ec50840f181be259c07884728ebf0f0c1e287070e0a27dca598a088e5f0f041e286b30d6a27ca078c0df02760cb40789647141903c606f813b065a1e042c7857d0d56144c2818a01140e03c43ec88f9214a2842078c3bf078a13cc2818121140e05644bf40df81be145c07843d59f925242078c0df01e20f5423983410a3605143978a932c8e504c194837914521c64522472f828a0d0439789592c8e504c194837912761c6449f472f828a0d0439787850a8e554c25b88af116a22ec9a988552cca1ec4a4880bf00ee5034a8798110ebd1cbe4f589330f0a554c25b88bb293a21541949813138a0de44e48719870e0b0c17943d581e22b2c3c580df0a362a542848aaf028a0efc1e283d512ba554c45988f32ada1a0c27943d5952a179456441f386525272078c0f113622b0453080df0a362afc0788a8903e626c44a88473157a623c25c8fea83e7179455e40f195822afc3c080df028a0efc1e296731562152438284f30a361a0c5448abd01e2624cc4785e52c6503c61e083c50d661ad4be540df81be03c40f989b102960f5455e988f15822afc3c09893130a0efc1e2967309e614145588683154a26f438286b3117e23cc39786e287ab2af4c478ac1157e1e04c4983bf07820f1454485e52ce613cc2938ab10d063b642a487052c661ad451a40f18a2607cc00e801525de025c4b780f112be269c49789b50bca020482540f192de007400a80970a061c6497783d5077e0f140a584f301e226ac115847293570efc1e089ab12f125be281871903e60f541df83c5131a26e44ac814b045203c427943d58f061e0456240f1ace60f541e083c314920844078863509262a7c31d89d681e359cc4b78a2b137a1a0c078852d149a58cc52a89550bca251252ac0d913ce17944ea452d92b203644f540f1ace625bc52481a1145626f4296839303da02fc526898d15262ab44ac8ac502b2020425c87a90f7603c2526c01d002a025c97786b3120e2a0a524c23716c928fe1c4950694570e7c23949bd8a961524551496f8dfe1c1c3828a4d2df625bc542894d156a2adc51888a18bca4de2296d67307aa08dc1e083c3117a212c46c852d034208440dc93df1142123424a847307620de45228a5917ee2952450c97b02b22a5a296c1e908e60dd41d843d5803a005404b92ef0a9a0f544bc8a9315222a0c4a28a8502b21e043598639094e036c1148705131e23049ef88a1111255442968474931f0e944ea43d5877e0f0448383d5131e26f404089552e2e25624dec3bf078226344d5d7171311263e1e09026920f0efc1e08aad2e2e2aa247bc3bf07820f0c810471983e60efc1e28acb137a)) (q (ReplayFast.packedGroup 6 0x1ec42a587bb26a64f3c3d48851055a0ac41a6953887af20e43fa410d80fe096c0c183251392270449980df0d8a0f0400e801502ea025c1df89e708e612e408690150dd20f5c41a84cf0dfa1e543cc89ef13c60de4bcc9554899f037c36983bf07821a7417389ef06f25f321ebc0df042e38bc0c0c0df0f321dac263410d8f220bf4415815901be0f041e183c50bb609cc37994550ebe5b9c4eb820f042e0ad424986350ee2195c2a188db11b2277c3ea883d2f465d8c9d7407f80fe24cc04089d480ff043412d801d002a05d404b83d70102008c0c1858b0526255431d82fd099e152c48c893f00f601fc0bd8181136a0c941da83bf07820f143218287050a09cc81486e908e61e4449b824d0fe6612c3ce872f0cae5e9c204840f0bbe3dcc26892ac8e5f037c1e083c311c2238c102885501a62494a40849306f25e5c4ae46bb8ee21d22321c273077e0f0490a983c87af043412b817b03020f041e2825b1db2060c4da8a45128a2a0c2a58a9101b218ec158881f040a0ace0d981a7150a59cc4d3410d81be007400a8175012e0c94086808113aa0a042ed8a911b8e1454544410d8306037c192825b2dce0ad40bd818102fe0bf4011858b052626d400e801502ea025c1da83bf078a24fc2678919128a24cc03f807b050211cc2ed86f312aa043415982870c86100c1eb91df227a479412686610b4e553a321c0df0da60f041e291e7227e48ec8f6410d8a960ed43218285054e1cbc086951f0d7613e445188550f8e0d34a40410d8a96037c36983b5077e0f0440388050ffe002c46b87f3035609343f4810d230e468426885a50d151cbe31d89a3080e201cc48800b11c206ac1024643877e190c4d184030ffe453c90687f311bd190e06f86d307820f1490891512476485a159c3bf0782471c20191c884b711cc0c189b5064e288412d893b145227143d082b30f6212e451c42b38456037c3dd9353116a555451a850d145e152c0ac87a90366069c51896731335060e2398327030624ec4e281b1146a1e4c0d6825b14520754aa993550f6106b628c80de8307060c49b818301be0f0c19283c12c32085c0d697650926251a0d6c0df064a11cc3f881830a2a037c16196e704ae586410781510d8a05741cf834912662544321872f285e24bc4578389279e0acc1b5418383061fc42398325035a037c16196e704ae58640a886c502ba08ac1cf83c5078652cc0d8989d123e52e445793cf28ae277c9ba88871325247e06f86c502ba58640a883c5078652cc1e08ed9137a2ac4560894b1362221e0a587188363145406f41ad9382256406f83c5078652cc1e08ed9137a281c0ac8a09129a06b40d8888729ee207c45b8926910f0d2406f8887116a249a443c643123e0ed49a9888712be2834a8b84a527de1ec4409807900fa002a4afc0df0a3e2804a358a10929b08ac1cf80df0f5222bc493d4b92f0923de12b82b083071fc42398325078a0f0ca5983c11db226f4115839f030627045038a0302b2256449381a104221ea424688af0f7623da493c95907820f1476c8a0702b20f0ca5989bd01be249c10b875f04ae25324acc791142125361e283c329662824115839f0782253440f88b70f8608140d4899711ee122c3b48a110abe523c50648f7892a23da4a6c96f0561249e1e083c30926284431a87710f22249c40f8853055e604c141837506e1249e508879107860f042468495116e1f0c47bd7750f62283404084bd1401060e06f83c10786586410b892701be0b0cb7382572c32083c0a886c502ba0f141e194b307823b644de822b077e275c54c8aa111ee12544a589a907120dac14182ad10361c6417a87d502421bcc0c18077010210ec540494b873e06a4a9e48f781be1b140ae8aa10f0e275c16196e704ae58641078151073e23dc1e283c329662a642b08a75115e26a49e78389055a0a0c1b547f188e60c9c19287a10fe2034c1e083c301b2036c4e0892713ad249649980e1128d1fc63d080d3064a0f041e187f1126624dc4928927aeca124a492c0df01c223de28a8a9c8fe31e8419280df0d8a034c1e083c3126624dca0980e106ea251cb17970c8f43271406c893a8e5f257453a872e8ebf1b1419041d5896e0752397c3c3078a2534a59893e8dcb1c0c38087f08abb4d1485445598ede1d22297d30b21b64afc22f90c68a5b4f8c95244998f42021a1c8c789114107ce1159750829f0ca49d840f1a032409c200904a81bf11cc07880df157e25644f5814f0abe2b120a7c0f112b2037c55f839103e60dd449283b502b62b1206fc0df072207cc38980f106ea053c4c6895904521e5c289874b0e922a4c31086a7095a2b144ff89d128d10e46078814f131a256411489eb07222afc2898ac51526520425c808110a61f0c3d8439181e214b44ac839109762b121c8c39f01e2053c4c680df2c122adc1e083c50f26215c4bb89ff1db229545569787137107ce07880df2822295409d414f88e603c44ac8517157e146c549872f0f265dd445a88dd26a608cc56292ef13a25e9c32b852d01ee03d422f8077081223da078c4990a3612642848391029e03c406f8a830ebe07cc4a5925711762154239833d28fa0dd450386a72cf907ce0788391029e12642848a83145e1d7c0f9847289330f041e284991db20e440a780df2c120f0c2ac92ef0aba61fc3c58547003a) (q (ReplayFast.packedGroup 6 0x1cc450d882b0496091c0b88731057217dc112949110a6212c9e7883580160e94125893513e2283c06c863b040a0ac41838301244d17de398882b05721e1c125824702e2002c49a89f1141e2654c09863b0bee212c185957b13e920ae39889fa8617212c9e78853074a0364117890306160812409c7873026524449648078f06002c05f8cba8e63092c179814b0e611cde1ad873706b9201601897e885730ae42fb837d13291fc61a082f28c87092c12386428fd32efc536822d12e51eb611a97fc800719b400188ac8f43092c123824906da0dac3b796d68ed7188415247398c425fba39bc28726651cc62bf858d049218ccbab82a48e5f054418d435186a222f2361c6ad2af51af62ed82808b1f1a9cc20458b86aa0c1c18493de8b0b22d403b94708aa326bc1bb8a4e87ab250449e837712590ebe1179750857327ec50d837913e9097e1178f22847b12cc6ef4025896e5272005c3d5001608f44c88399004a092c192858a804b0f54005823d13220e644f28591004a15fc00982b913c21e5c12f85130a0650b409083d12a250ae64f289cd04661b84498425f939a145428b85130a0627a44b089d313b217942a8423d801608f44e383d5139a27943c8824b044a26fc1bb839505f20bd4090832504bb1cbc1d7423d849609241c79424801726fc4f689cd0b0a26441be822507aa092c2c796ab10a61f8c00582f9024208f44e3825d3112277211ed42b1399002e4f685851322163c1ea89e5070e271c361800b06822582005c00b066e270a005c9cd044a5aac425883d1432557438381a7109a23a442987e3109e20c41be8791123a08f415b82b902ae1cc409281d90e6a4e8404f965f270e204c35e800b04be0c3a398c9cd044a5aac397c8530fc650aa361c9cd044a5aac42987e304960bdc090942a8b1f0f544e6824b048e0c9417b814512c20cb419386c313d116164df83d504960e4c2c243d5939a163c4f683d506fa0de44c885f7138d0f564f2858f137e27b434189cd0f220f544c885f70726271c31587070e62242442a903704960c940a582f28d875b9c4e143d58b1e27b434189cd07aa2774361988487ab27344f2858f13da1a0c3c8825d138e1c1c1ea46c392122154a484643867e5b9a2fbc24b04920e34aea45df895e53222c7c6a7137d162e17a89be8b0b052c17c425d838a09722bec24b04920e2ca1245438f1a557a286c23703cd134639c87510e6d133e110955d108622dc9d444738d6a055c3ea883111e60614b5b86e3024255321e1c4fb039d0f0605894a4877f17042ce85ea876b1b0c2ec405d8b8a01721b9c37b19b5097612582490e3a0dca0d6c225044625020c0c79128dd037e259849b15b5009e013900708124a1a013c4030802403a011c22b0bee25fa00ec5a5079100560c080df04ba0ed400a84b9003a148c495401d830212d41e04015835a0974011802707fa037c00e80150a3a025a1dac25d035a0efc0c080df0a2a0ed41e0c4b912a10ed60ba83fd003a00541da43bf82ea09741fe81ad0302007400a84b5076b008c04b80268047008c06f83bf078201dc80a86fb076a100c92c425d8302008c06f85150a322a244a282310dc211ca0d6c0df0a2a037c1e181ad0a3a2614bff8a89092a008c4a8825d010208a4a629466878712541e18472878b102492a41b184f640520c0c4cf078a06040118a3912aa220c3ea88b303622af4aaa8472899f11cc1e280df131225542918abd096e0f0a1e2c1ad1521009e01180df077e0f0480a86fb1ff6009c7fe43c380463ab21dac023077e0f0492a840d24c506060c0898907820f1476c8aa902b211cc11580df0046007400a8955076a01dc04b81890a3e1f54b688abc876b06044c483c1078a3b64554815908e6008c06f83bf03622af43c9949f152217f421d8495121d096e7fe84012005060e201840f24cd009e1ff8ffe8047037c28e818307fa007400a809708e6008c4c4879103060ed42ed8963125612e46e3956b004e2614470825b12f50ed60c183bf07820ed480a40278046258c4c48a2b08e61e440c1832501be163c01383bf07820f0c32b88d911c64f3c42a892b3062240c9f6981304ae0a0c1ba83b52b12122c24686f30ee2084410b83710ebe58d44b343b581be14540c182b387fa132212dc0db01be14340c180230b1e15f42c58585111251ac291897c83ab18ec71397a68307008c0d689790303147406f402381be1464011410d8c7623da03fc7952f29008e0c183c1078a26d412d8ed900fe008c522894513aa2a0c159822901b2152c0ac87a90f7606c454481d501ed008e03f83c1078a096c17e80230306162c149801d002a05d404b80df076a0efc1e1810d0de609cc0c08fd7202e40448098fe11f8a407c120805f0b8a098c330860b0b4e1eb20c0c3c1030240b47ea8fdd099e268a0c0c0df0da60f041e285a503021a2c2b886611fb240947e6805f04c6133e42095f88303239447687ff0ffa57dc7df89a31f8d04360ba80df04b61b140c183250b1e009c086883505b61a841e083bf003a005404b901501be1bf43cc84c8821b0f041df801d002a05d404b901501be096c3628325042e04340c086fc821b007400a8175012e043403f80df04b6060c4da86a102a20f041df9015092a0f1476c8183064a037c2c7802705b65b9c12b8473045624dc4fb8a0701b2) (ReplayFast.packedGroup 6 0x5eaa1aec2230016092415286211f5a032c25987570f120d7453b876b8c86288a187c00b04923eb4bab876a86170c3c1bb824b049206aca12830b001629c42e1834314ee1e24403c6a70e9a1b0e3108fac8aa306ac1258550861f092c12481ab284a0c2c1878a1f0aa30cdc160430f849609240d5942514820c3c4b6832714a6002c111863b03f25d42187c517029d0c2e4fa837713f5053e0a78a7114da1b0c125824903565094441814f035627ec536880714e25fc4005863b30ed053e361824b049206aca128551100e1e4c0a782a50c420c2c42189b28617002c1bb830f14a5053e12582490356509436185510616002c41c837714a627d431d83d5054212ec397814f2fda295a41cc6c3049609240d59425132a002c4d9863b0aa2220c18583d505421cbc0a797ed136d0c2e41c830b14d920e61858a7106161b0c12582490356509451189fb07aa092c123817114ce09240d594250f421e3c00583a501b212ec9fb8337284625ca185c6c30616092c12481ab284a002c1d282470aa2151c4038793107226744cc89b3069e18ec44196cf115e22ec45e88550d5a28949d8488389760f52421c00b0c76210a41cc24b049206aca1286c30aa21e4c403800b06ee294c31d883910871884257945e9073092c12481ab284a1b0c1bb97f113e920d68e78a0f0682261a403c233044e268239cc7930f1e29c2361c6c3129e1b0c53689af049609240d59425149e0c2c005824701965d5c83e82a9157607e47c445f78356002c1d2824b048e08140a885f68d871b0c1258249035650943d08739100312c4a6447a19482069c4d047398e72069c4964739849609240d5942512791b0ea0989a114e21e3c74089408bef541419145c38356092c160435d801603641d2824b048e41f484a830714290c3e31d926a86170c2c1878a6d135e002c4a78abb27da4f447c4430f8616002c124830f1282268453880d904461e3c9f684bb103e4f3c3e188d901ea1ce4abe430f80160924119830f125a26cc06c863b27da12ec40f93cf0f86236407a87392f4d0c3e0058377034e51f442593cf107a0d743ad82af01b2177c4a9430b849609240d594250016293c49e8a5327da207c45b855e85831a9c17a42b990a60eaa0d5c1ab0bee2b1c4ad8a7b001618ec3c88325045e07e41d941ab8bee1b0c0d5822f045624a41a0893483571b0c3c385f7064a092c12483b303561bfc3ad870706da294c49e81f989661cba0d5c6c30f0e17dc19283b304fa09ec0d5833d06820d144f882b903f224d215cc00b0c76283a0fcca0f10961e1c00583a50e5e07dc45e830b0d6a1afc4038aaa83571b0c3c385f7064a0ecc425800b035607e416082b90c76002c06c83250766214c1d2872f061e07dc25c833f040a25a451381590a2228b215cc2b9146d0c3e00580d91096214c1d2824b048e1cbc0fb84b9097622f410286ad02a20c8c51d8a2714661acc2858a2c8583002c125824712a624e431d81710f42190c4a4893d2e02255a0fcc6c30f0e17dc19283b30356213c42981f903fa24a449a834308e6255a0fec3b31096002c1d281fd0e5e07dc18588bc83fb002c06c83b310a60e944c38157040a151c2a581f715762a9caaf850b01022a320fcc00b074a1d8431d8953130e03640ab82048357213c41886c30bee09ec192800b049609240fc81a106d607f43ae863b14a6248c1bc81ab035e0ae451b830f055245344028fde85730cdc50741fd849609240d0836b03fa07ec42593cf0d861e1c2fb827d04f6002c1d282b1055e22f42e18839106a1afc35986b705720b0440083531fda547c42088429003287c3218a568583092c7e1915d2a3e200416042b986f20ae419b8a1e85830d4c08382c0908700c4126483590964f3c0fd800b055e092c12481a106d625245238aa7106a1cba41cc84b279e07ec00582af014e0ac4125824903420dac41c891b127a0de40d5835322ba20147f648398496091c0b8884b279e07ec00582b1074a1e1c0fe88bd0b8609240d0836b100e28dc52989870d6a0c241bc915d1fda48b401880812675201e42593cf03f6002c157824b049206841b5872f0972129c25d8807106a142c521483586f20d4c7f6922d01de193c84a82a1245d201e125824702e209240d0836b150e2a6c5278a3307ce0de41a986b5245245747f68b3724591cbe42888dd10a61f0c00582492f4e1ce4b3246c38bee002c1258249128229c431d87830e5e1b0c0d0836b1482069c0d989a114d2201c1528c230c4229b425d945e8d8717dc3978a710f06002c31d894101b21b0c1d2824b048e20d451181710c860cf45338a7712e6152c359815927bd20d62fb872f14e21e0c005863b1282036436183a513f60d041a1897314ee5a442a3854b14da299c28588a114b920ae4b9851714d91cc646e957c8e5f25041148973068227ea2fbc7310bee27ea361c6ff0e0a1c1cb4f45f7905617dc398800b0496091c1248787057224d45028a0f045e604c2a5863b10a6212c9e7872f0342210c1b5831d0d8627d2397c00b126a03641d2824b048e20d4397820490571cc450d45f78e62286c1258731048e05c441588390bee07c43c382b90762212c421d3cf049609240d0836b00160e9449a89f1141e27d49f6863b0e0e0d4c45e89030606489a41cc24b048e286c15c8ebf1d1e3b6c17f89f08bef)))) (q (q (ReplayFast.packedGroup 6 0x3d520fcc1f71e5d06b60fb8dc083570e8cb484187844e509a0a9c78519b1053e1228152820b5984ab340c98486205202dc3a32a45008607283ea8037006c02d8953128200842ef894e80430054005805b12a618ec4a0801b029e06ac2c8857f0b1a161c11b87970f4a37d424a80210a2e24a41158fa50c424f8c9b182c080b70d740a781ab00b6032408282370f2e37d455985490366145c0a781ab019204143d28495045e002c06c83a5130e061c0f680bf054207f4ba28a14830f261c09081870a2a2b0a0c3c22f001603641d2878d065a061ca66808102b22a342858aa6820b08bc00d8abb096251da064c22f0036002c31d81f92901016e538805b046208a4415405b80b603240d68a6c819300541aa8249054a1884259800b01b20d7400d814f035616442bf858d0b0e08dc3d28c23268e07b40f58a69004213b40d083ab11c223643e1883d01ea03248bc8105275d0eae00592490f1229dc1d589fa820b12cc005863b01b20e941258247279e22043d4890329fa0c1c0828a63144657c425e86430636297453b83252e0d0d560a785470a9229b46118a6880b712cc00580d9035602fc15080f50f760f54314835500b6151c2a48a6d0eae29a21aac01b049648aa02dc00b0c764f3c48193ed107a248406c835d00360e941a983550f52016c1838737144622f40fe878f14d90f56005863b0966036407a87bb279e240c9f6835d00360e941258f03245e0f541a987890f5229dc183876a87ab12cc9ed435d8492092c0d5942506ba02fc005893d01b2006c52984b3294629021aec24b049206aca12893d0036002c152862114a618ec259981714810c2e91c9189212d0b060f681eb2686319408d41fd801603640a781ab074a092c12387a5092a5414b858a148037053c0d582c10f4a12540fe801b0016092c1238935141e08bc31d872f2ea20c9418589f10c86508c09d97a912c90c2e193832912ca148c09d42c18036282c49a81ad141d07f600d89fa835b08c4005863b01b2092425d855f2f3a22d431093532d620a9200dc14f049609240d5942500160e9400d824700260d740fe8a41128229c406c863b035a0eac185897314ee08dc3cb82290f1237d4534854903661c2cb488a23066e16120fec14f049606ac00581fd035a0eac4c5953512ae2b0c114863b0e5e5d4419282c083fb0d743c6824b048e06b40fe83d5125208ac1969751109e23cc239893902e20cdc4a496ef05e90f560fe83d5096615421eac1ad0b8608bc19683d51305170e0a781ab0036091c00987a5092a1544192858585025b6404b4551845e002c31d872f2ea107f60d6878d029e06ac005824712a6261c06c822f065a07f41d987a5109e12542398543146e01dc19b828087ab0f54c1b892887ab002c31d824701b212ec39793b1064a0a042c2855e86170eac0d687e9049609240d5942514da29044a0897314ee1ce425d83510616288a1d5c1ab04961a741a182f486a35a3c195847311650c2e53684bb001603642a3863b074a092c12381710c86299c2af8a7727ee1acc1a888ae83fb2aec0d5824b058206b44c382330f260c949d8884f06860cdc5618473146d06b60a7824b027a1fc20a7c1ad029e0d744ca414f835a24b40fe814f001626cc31d89a1045e520439784b90a2626920fec1ad132a092c12481ab284a06b44ce892d134226cc2a8899903fa09ec2e141fd8f22002c31d822f048e0a0419283412a5e0d3c1a681fc835b0c2c4a9824b049206aca12893d034e0f544a081ad1f12214c3f183ab0bee04840eb45f784965f8c0d543ab861624d21aec27d0b850c3e11c85688617002c1ae830b044603640d5814f04960924a1283a5048e0c3c0b886e30bee294c55381a70a961e843d4884b07551e86125824702e22a9c0ac8517130d17de125800b044603640d58797049250941d2863b0f225204427884b0bee23cc9e793ed12061e843d481a1034e292c388937309ca1d223d0c00b0c76092c123817105fa09240d59425074a054418d8323064a1ab436288bd106a1e8452b483584960d548ae827d04f648b47f695fb10823b1a3d0c24b049206aca1287a08dc7092c123830f02e2002c1ae830b044603640d5814f049250941d2854903521b8c31d87912902213c429884b11e608140a8831b06460c9435686c5117a1c2c52b87a1948e0564852896d0a42290a371c00b01b2092c12386e30757604c1d5878d064a5b9c56146e38496091c0b88aa70a92002c1d28853040a05440ac831b067a261a187c00b06ba0c2c11180d9029e092c12481ab284a0e9412387a1061e15240d486e314a628dc561870b0f1a0ca435a981310a65e2c1028157060e20d2371c1a90a92002c11180d9049609240d59425074a520442982050dc6287c0ab851712d91b8e005863b2902212c9e7890327da20f43c8854901b20e9438593af117a162c51d872f0d6612e4516850b144d0c3e3d0835d0616053c3718791061d1b8e0d58797146e2b0c559878d06521ad438898130e92213c34188f30dc51e8628a814e8eaf1e5c9e145f7801618ec0fb872e86bb0c2c111800b01b206ac0a7879704960924a1287a114e20d74150874d0e96541434186ff0e2229a42a485f714461d5c34d8a768eaf29a42a4800b0c760e943c496910a2e25ca2fbc24b048e05c42fb8643063a299c47c8a77064a) (q (ReplayFast.packedGroup 6 0x25046b24a259a1628946b544f78db613da525c22d15ad291e38d8592948b5d0c8944a43a0b2418c22d905a9483290488d8fbb0806448a520ca41081e10047d94a419f6210248894a3ba24244642018fb894731b6c9758409208528de7ff92710812498a51ac6cd0d92164a519c5050da128be2578a2e9463186435b4a2f89622dca516d4452d1928ae3c4878b1b1128a68b39171080245a2513d0c9217e100486f4173803e05ca0aacbb119de055467a4a2586562f5a511cff9249e100c9284a2198de0c9c5d04a1f8db64a2a50dcf171bba103c7804a11846e54442934a0f9b2e5f7c94e8401251d2836907921894174144a3a901d080240aa4f0ca0b201e27848054a0b94164a4c203929c9417282c4f0c40508224022360c6c10df9009e01389e124fd282e204928e94131d243b78a078bb21cba502d36d2179280e5978327168d2806368898c93ff1b1437e49fb9a220cac5ee49f78f2a1d1a4fac507039d27c610889ef841607a24f6c76f0eca1bf24f5cfcb13d63f14208919093d7102c2068fd093d31414a8949e7859200a24f2c1730439278e2e091d493c34a4c207900893bf313c94d49dd8b6656c239cc6c10e71233e02a85c1119d276e25b8cd493b306440cd821c93af32045cd832d19292756441821c93a7044c01449d193a241d42cb907293a316742d190f0939b586c16b8169137127263978744938f0e9c1648983005127165948b5706522cfa4e1c3290275270605c821c937f0bf44d149bd822a05ca07ccd0d1a4603e24ddcd5b064e34724dcc75f064217242ff49b7aac6199a4dacd4f0652344a4d9c6612b1926c66a584a71aa125e64bc82d881931984064439b8d6e1d141d3839a832707040de80288263011c0c68193130604c406881db12e526be05c84509353082ca5e492f925e5a3a4d3d51b290a514a098c00b1306011c09880d0934b1adc02c90e0934310841e1499d80de01ac10e464584224f4c9a186450921266e02b840902fe00bc04349998b4a510a4cbc1db0439265605b821c906b0cdc41a444d889e113430c853e93270874441898e80e3168c127405980b201c247bc05911ed264602c983a931f0164b3f498d80b252324c5c05926dd262602c8f4c930f0164a55498580b2606a4c1c0592e2519ee02c867a8cdf0164337498180b25cca4bec059267125ee02c965c92f30164a7c497780b254fa3b5c0590ed525ce02c93f08ba301642e8474f80b21d3a39cc0590e711bae02c86ea91cf01649c5477d80b24dc2087c059021d1ade02c877c843b016410e425d844a0ddc12e411780b219ec08b467780b2076cb3f43f780b201c41fb44f78b32239c34541cb81fe072c09642758cee09d2266c4cd0d6e13da2e2c5c50fdd24b6330892c92df1fd43d195da92db19b415f496b80624cea4b4c6611ee5259e0188055010d259600694ce92c7103c6754961ab723b124afc2ff0579257617f89a280070d2c001495b806e560a4acc5a72f79255e0188d6692ab007c27049499292312a24cc40119d5014e029849892a700ec99d495182b21f624a4cc2d1869184e3098b8306f22e124a0c6bf2dc524fe34f86930b2524f6331859f0e5a181c34688e51016208c004493582fe3c6a496c5a92c99204e16e82d905be1902005c01b0016204c4ad83951269204e005801b125a0e4c1ca881313762524563492d8016006c50d839913f626544a48a0e9027006c1ca8a7a8017006c1ba800b126a254c3c1894107260e1c4968813127a2134474862b2aed002e00d800b0966283c1c98387136629c452980cb0f0e5e82005c01b06ea002c49f8a0f072626cc53880cb0f0e529a49fc721127e002c31d801b06ea54b43159817134124fe00d8393127d253e1258247067a508a4a6c85111ba252e3c1862b249125263c8801b06ea002c25980cb294d251e06c891e928b088cb78493f801618ec00d8375143627ec31598169277032c767407180e2581a49cc0cb278924de0e2871d070e5be2499d5c708a218643a54931846a50340f2492f91762154c10492b80ae4faa494c0e50051249e0ff8188924b0e5c0dd962092470e54bf8438b8716005414795450b2524860dd87ac923f12ec118943c923b169c7a88e3c80030004003812a8fd71fac1f044d98206136248dc5870b9a172c03a802892331c1445e88af2751243e3ba87690df9242611f953691f308a404085efa8b62fda2f6c39903d915ae2f7856b0bd923de2e7981c802b0054bb948a1802a3652328c0150ca11c5600a8714837f00540df454f802a153a441c015176517c600a85f08d8300543604843802a52da420c0151a8520e600a9730906b0054b9b482b802a5c0a40ac0152e1d1fc600a8f088fd30054b2747a1802a5522098c01502611dae00a8cf68e9f00543a74739802a4f8239bc01527091cbe00a93be8e1700549a846e3802a4d3a0b5c01502d500a600a80288b2700542c942b7856e1e72370c24b048e0cecb73464384565f6210ac2130429054e11381528c531e0c65d45f7845e0eca2efc78729c9170e31d989086bf12541af407380e647f22c8c7110e89163611986e08b0b16b4be145558f265dd22a8c5a91abd0a6e119829a883302c4c3043eb82d215521eac38b2fa50eae20c8ecc83ef07dc724435d83ee3c421aac1f71ebd0b060fb8f58849307dc73a41fd83ee) (ReplayFast.packedGroup 6 0x496c854846724f1416e85b9284a0a304ec66a832d175d10ce1de81030865137693c84dd24b540de3b785d8a05b04dc0ed8059005107be27384e505f607ba815c22315c1279ea1d89e706d93efea1d836d05920dc4014820f042201d276bcea72dfd30ce34a86a30b252f3e06780cd108521764c180d08e9f0a3cbbb45a185ea3b5c17d4135826a1d3a1e4c5a110ba0f225b2c29516c92a5639694368c27184c54a8bdd06ee2f3a1ebcc331f7d0cd619a83d704a1405ec1f9016a05333ac92750258b96124a2b5c64f0ad5408651a8320a02f59bc1f996550ba60c82809c6b711ee1b42807ca3506391a3e0e980048d1330b416e456d8d1e15b43444a6f829a29ba804cc2d05b53ffe25984af163d3fe63f8848a94032fbc29285050d3228027f6d07503a643f26d8d75107665b546d84fbf9f7e34c41bd8d729fd719046cf4b9186fa2e427efd57919cd075666f8ccd18b6338c0ea8cdc9fbb4edc1afc35f1fb936662598d989fbb4b4c23290c09fb316742e095de9faf26343634fcd985e30c425d8aec95372a6c8b04fcb8b4e4cc27e4c79f2c61302631d863918113f1e32791909553118c5544885910a07927e1c64f22f53efe6198c3c9f67074c88c4f9d858e5dfa7c0cceb08c641c27b9cceb23553d7e39f873b127d3d665f78f558f3626326b2c20f1ac93d462578c2e9e9b07840ee821c94c31dd45304f438aee5102480c2db1202261a616c1151859291639d85d10e6d1bf63bb876d0df9290e5218a4508be119c88a4f3b99c23ab46664f2f8c2a1142791d3b5279a60a278dc7950df93c46487849094631a6c5f746158c2a28c2784d5cf08a13c166f38bee9e074c0422e90e299d333a4259849b163133a6590849d19d13c061ff91229ceb4b1473a92fc9de30cb409d4617891a122c10582170c2d3b6e1d486c5131914962bb85249d9b38342338eee9c4f00fc7134ec5a0f246248e64ebf8eb65352360c7950d813a666c78be51de2354a74bc4792bb259b2747c7950e9124fe1d4893e9d1b4a6c86e81d3225539d622e90de9cbb57e4713824c9a233444840845d23dd39263c48fac86cb0d94717d59105b92a9e01c8aa69c4f00dc01d90589bbb37743334df5ac0261d43334ddf8eea1dc434087f09bbb61d4b0e4dd78202027c303805c9b8b0df46934dc18fe212426d6ca351085365e2c48f3a9b2b46948c7845d20e1359610481e483ab126c0ea4d1d845634722a7c01b0a9d2f7e25c9814839700d40e542758cfe09d238bc71717bd357e11393a89ab719d47464d4b894e51ca557c67d155d277621689dc9a87024c0468d3f801600a22e8c2570ba110ce01784329a570eeca784d2387463c1268ec63b1f01345e121984a9a270e8cb5447a1adee1e82688d1dd23b6116483f49538b82254a686d0ab24b9342e3208e1699ef33e466a837d183d2dd618f96f70e15298e3ce8dd691ab298c5ba462d91aa18b266cc1d31831332e8b58ceb24b12dbe3c08b6e998b0c6c190824b1469210eb7b88429977364c5f3832d1aa9217642e862c98df496c932840320012f0e96a92f50806413a51ec32d06522f0a24cd16f24b6499424c9276944b28f45124c6599aa2ebc1938cb697c3344c5f083271a9d137622d926c82d717242e5852702d6140426e891a989f49e492d846124dd312e0df821c985b046410e4bdf85960db25dfcf7d08ce388a551caa324b52eee66a8f4319892ece164836a972308943c394d084bb1e3412e4a5d94ba0be21b9c373197d2dd697d92c308ba4372565cacb201911de5d4847719612d963338e9f281d2d2e1bb8d3e9623306c666837d19cd2b2e951917f166e4a42564cc2906fa341a55bcf1729821eaa4cfc785133e1582531cab727ea298a563d03d2586103c98a4ac5880249da561d03d02fe44aa2a9c5530d6d054e1bd815295831cb482148858376221255fc7710e952af609a814700512aee202902c910b084c10a81b9110904ce0a0813300511fde3fb82508ba30f8c2e84ab991ee296a30cc3bb199514de35b867b0a6e1862467c599119d2ade96193f521812ad627a96269567083c05e870a9563420c15e9078955f0da408c82dc955b0dc40de897906d92aae27787aa837f06fc4d74aa59b5a2a948344aa988aa435a321c1570c8527964b989e486730b0c19c4aa7807a4152365c6cb0bb12a966d6906a954749bc23190a895435b945508411081a4972550cffb0816400a54fc2e71cb924d601789348c33186438f4a9d80ae01548ea405d8772017254dc66323612a662da83d0952f17243684a958c262e42549c4fb09c12a4603a8882951b2a1c5f28bbb06522f42544c67d05e92a1ead08327065a345a542cbe717a22e1c7678bde9507003c4c746e78f121b9a540c5a50b525ca48e24a7b8b5a1cf44c24a79865231aa53bc1a91a5529d60bf812894e31c5c38d88a094df04e40144a618ede2982536d25f200a100c9344a69a4b21b6c9644a6793b25192531c45521a917562ea86fd0d8a09b2530c61f14692976ada84f2910b263438f4105820a5b74442919c82e7005c0b94a5b80b20fe20aac15502752966226811a94af146428d8346927f28d435b433b867624fc37e4a5594aa3e7420790cc86730ce4a544a55a176430c2048f9a94a7047c01445538aa61b2c2c94a51962a2b441938b1093f727ec6b94a4f9a22))) (q (ReplayFast.packedGroup 6 0x3e7614f801b04ba1cfc135827b04fa40548fe8f172c0a46827c0c325196748c46594f3b827e17b2159c25d0e7e1a9c135827b053e006c28d8347075209f48fe843a84bb09ac390827b05320a7c150832504de09f479d87a51426145c3cb8559059e081c104820d28023e7419b8a5d0242139c1708fe5056612b42558b4715ee2ddc12e8b3885673e048c792d5056648d27f2d20f13d640bc71c82b31ace49027cec34706464e9486684f29e770c947ce8f3b2c0a35a279dcf9d1e760d0413e826b0e4209ec1508527241e40544f5902f09f638e41598d6709e60b849204f9d9e760cdc13e826b04f610ec282829f00360a641508d0b09ce0b84a128f9d002a0fa497d4f3b84fa09bc135827b05320a7c15083252672209c2ac87210c423cecbdd89eb2dbe38e493182510fe61fe440588d71fca40bc159868d0cb64d1416b9242a68b04242938a8302e258442f6502fa63a4b2420790429fcb3f941a486412ab60704c3e8d9f205e4ada99cc26b25254bee36588d4a5270ff47ff920e97772eec2579740a41f3dcc9614a8397164ce2520cdef11a9209eb0292308d7712440718d9e84d718bc318829f003609ac35386950d76145c1a38f5f0fe2578235dc6950d4e1324262920f14ad0b3e3b486ba856738e42d382512b162562135c27b053e0a8413e82cf07fa0acc2b285630a061d243b887730e261c4438692930986138427990cd05660a8414f827b04fa0b3c2b285630a061d243b887730e221c341fe85172526130c27084f3068e4afc14c826b104e11f45418d9e89c3139c08b84e1090203ec374802714aa290493193d8a5270a7c15985630e921c443b892bf0ab2140c16783fd04fa09ec14c82a125fa139c170826f0bb2130c23c8827a45e1a069139293104d0ace15982ce862730b44c442cf8c620a6414f92fb06261904a12955b0e2608440e08d9f059e158c3a442cf80361324262851b08420d1c24982cf0fe109ae00d81ed268e4d040a4955904d6264a189d2fb092a188419283130a2632ca189d2fb092a0a7c1508621064a0c4c2f68f3b0a364d12189c29f0ab24bec13e849504f6006c15086210242139c0cc8347075209bc26484c50842141450387650ed2176400a8681062600849a593410292264c9a8c21f064a04ec9a78cd517525594668534fac8e33d49148c60a6970c949a2cb8b1fea4ce6ba08bbb1d5a5e7431d8c58a66336549318ceb04a2478496887f30b821e7c3ff96312a3e404297dd2fb053e0a6432094252ab61c4ca1d82e10422367c3a492fd09e61da42b1850509f6550297dc29f25f63e76386855926623e7452e533189ce0b8434052fb84fa0a7c14c82a125f6158c28985030ab21d2438892fd09ce0b841378a07098611e47fa930b9b2a33ac91652fdabde0be297dc29f00360054264829f0ab209f4210826f140e4bbe3b485d88ab31d9c2ac52bb83a643ea956c6b51e151b2ea1a8dee87db0fb436552998ba20052659cc5b19c62c5c6598ccc825f18ec0974baba4622eaa85cd299217148c667184b3162d3a6664a8d8f0c763a6281acbdb17fa0df45c74d69af36591c6b4502fa05e102c2069034a05f4bf4207902ea40738e412891df0fe61e7c9d19231255a49fcbe79202a3bf472c8e991df2f9e471a22cd2bb08b2430a973c5c1114d32ce117922897572eac62d8ce3199a347465952bf803618c4954c72f0e91366ea8a934b0cfa366a94eccd5196e31845d78d1d19e911de7568476940f006c3188a06a527103c916528f843a0da48044a078e921dc4503528183a643aa938ceff03e549ae3b2975ea4c715442d3859d25b149665ac84b31b21495e6aa8c971b22346468e8be69b6745ec67592809adb36cc6b6979d1ae136ce7568db2a4a3365471c95f904a21674968522fa01a4a1420792a2a0fb5c14a8e4ff5a0fa45fa413d0451fea40347f38827206548b691a92072596209c95c4b4b96963552915cba7176a0de45d452298c7651a2913d2d121d611749825219837614f26d9d4691b65485e0f693ff2c89121e1d2848687e72c846108cfd198e088c1f95215819603ca11ec639047948461bc94d2a41f1fc47af520da6d6268a8fec6950e7623dc00a4d0b85f213cc6858a5c8aa71dbc3ba87770aa526be30889ae9897184423e8c4a9fff3ffca0151efac0623528f3c0bb06ce0a4a8eec13f280d476e59d837715f1475616183390ede0db28e7c13f21b7436c49851c9ad2a5f4495a840925b126d64da8d8aa34337a42078f5ca2f330a41948c48a2bb13bc3a65151888e28d2891c13b19aa0ca465b43f789020fda870d12321c145363978746a253016410e83f701c600a2870c39321c1448e09e90daa21728d4a4a50e1827a24c286dc0cf019a1b8ca0349958166265286bc13b19660ca466650cd8226261a757c6db0b3224d21fac32b1a010fce065977c878b282c52a84672c85096e1f983f50b023aba0c1c3c50306096a85fd347152307ac9a08a9093b7276c58a40e78032039c61650b7891e3fe407283f8a1570204118940b2d19278e2df89e2a12b5b0493c416f82de4252544ca890b4142962339018a12f3334b93813aa12b0394bad5083aec22c52840d72b1a9d309e5ab832d15b12e065c08c27170a0cac61e43c5a4ba0f147fd507f8bee51fcb32507d99d64a1283cca352e392ace10b8ab2a0d7) (q (ReplayFast.packedGroup 6 0x146c94d8b8b186230bc53f979c955b13b409c4a078c1e0e9c99b8aad09bf0ea418a898c81c70a7c09c826f04fa156407187950836281a071c29f059e156413e826f0c5e002c09c85b30852106c2ec859319861384248848b0422038c26f845099870a7c150813909da07b43108325198632fc7568feb9832316458a988b19ad330e09c842909da0a7c31785b304fa1564167826f08361764150827b266a1c8417c967b1e5530766688c5f19de330ca508c1c9fcb27c40684fd7842206fc246425f84be2c6658c981925ed3eae49487f1091d2c6658c849f164136767d584b3093a36727d5cb7709362d826eac6b302b2375427c4f559eaa18ca7cecf9d006a00ec8364f9da1ee00dc82e4f818f2e4aa27afcb8717c6230c5e84cc1ac0a3302795d319261a359c8d54cc399863cac6684f5195ee2d1c1be8b789e03476c5a44eb78016365cad98ff909c13a6e2f28c309c6b158c3cd4dc5a5224a8c20092849b37102c7804551a4c615448ca859923212d7e2558497095a2d7a6ccc92909210b561d382d496632cc461046878cc61a1c127454381b2150a65ac59d27b1194649486510919305639f91fc96d7100c8cd4b3197fe30645bf8d1d1829103635a8cb482bf2c345988b6102be2daa1ffcf171b320ffc2068de29b333c5c74d8de896e740bc5b9840b081a414a58dc62f0c6228d47af8a0692a32c7c56889511635365688b912d081e3eda6bfc5032a2535b610585689627077c8164153963e2c9457581531625185e3338616952f365c54b8fd69ad31cec39f898493df124432289ee9a5b08442494d118eb65e721a8c22d06a1330699e84b3095e2d4a32ac7890ca932fe09d8c61183e33d47248b1e993350646964bbba1724a2a55bc033007a3eaa541cd4119ad295e6cb85250b6261c4bbc8492945f033437ac0cf00511a5e39d873f0d2e4a6209ac25707c604d2340ccc1199a0ddc60d44e1945e295a191ceb7098909765dd8a8282730a8414f81390646140c28a825d003614946cb83370da213842778bef30e2235455b856313191386150829f053209ec12e813904fa1bd41918337245e140c28a8b331a16139c17086810c222d2c1eb8c3109c2179464c84ab21bd326698a846325a113863088b4b07fa130c23c84e09697190471a845089c35c5c618432389c204e4150829f0a2e14541a3850304ba1bd4192826f268e08dc3108d97242e0c8c35687670ad2125409d86e719ae2ec444a8cee8dcf179432996750dcd138609c85150a2e0d1c14c827b04ba09f437a829f0542138252acc1919323072270c5151b2e548429285170752140c1fe813b245e0dcc8418641095a2904b6f8a550ac61594261847f07f213845a54a418196290460c8c99912a2dfa5a5c96509e5290660e80cb16351bd637a813904ba0a7c150851314822ccc11b8b4a96bb496492b4b4ba6824d1c4bb8fde948304e428986f504ba0a7c14c894916222904171933717dd290614f86f50272144c12e8b1105322524320850305424bf427382e112924cdc1b68b110e2e1904520930a929325245a58b5d1b8930de2598c17967e0df45784c099a3a30a25aec34906f62522552cd511b220df46234a7f8c7218ec61b8c0906fa326237ac29f1fe9097e66e8b17199a097c671413984ba09ec15081390da609f41a1833f14fe146455289eb1c721bd42838b5c96e7407c20892d896bb40542928d972c0a0fe481780192b0a0b647f9923312c64912552c1390a320cfc1a1825d05320a7c1508aa516223f7caea8d9b03d92a9609c8a7f0a320a7c1928d691b6529fe09c851909910dce53f8373182d04e613e8aa5027209ec1928b5d2c0a2b1a5aecd69241d09ae5ae8c811aa209ac6a74b5d9d5a36249148c90954b04e4264426b8c7658fa09cc13904ba0a7c00d82a10a4a365c1358449b0e22352135c26b066e04e42244a579b322d7424d8b72931f18ec46040c99cea2a9468885c119d64b2495b920501924b02224c25d1b2e14141fe8299053e0a845998d0b05c2483c46a8ff50c220acc3208a4106d90ace7a88c3084d704e4949415599ae316458a8cbf19a61ebc66a413984ba365c292827d04de0ff414f801b0a3614142108155066e1b4409c98711f0104e6192825d092a0a8414f8b330a4a365c36884c50f3609ec00d82991a160484273813905c20534494826b08f60acc3208449005201d40a88ff507ae30bc30996d50fb10ace3088a410d6e3c5c6758e7c84d72e2c2388621092618d43b897791ada14ec2ca8d7f0566365492883a31c7233ac3f987f525a2477c901879f0f461704bdf86b32c6217a4b6a92b524fe1c94a86415585420a7c12e85050a36365c24a8621064a548413581ed09e6132c5c58155269e336c62c923f183109ae150829f053209ec12e827d04de13140908a570752365ca9084210a0a146c24a83fd003618847ce847d131e4d44135498f8c4208ec4c7800f1fd64d2a7cec2fd08e20aca7c0c2ef156e3d625d5d74f0f0a1e3c6da4a418e3e38d46cf492981c624a2159cd951c724cc2135d0bf029207b212ec25d0a2a09f413584c904ba1a6c369872104f60a84310851d06860cfc5d596052dbe27acbed902e84d7146412ec631053e006c150826b04ba1a5439d873f0566284c103820b041a13948fe853f1b822902159c2b304ba18847ce86a71f01) (ReplayFast.packedGroup 6 0x2de05b83649813108c74b43ed8c8e0fb25d5c61d23cd2e2e2ab8baa8e9f1c6c3a749d38496274a0b5c58702d5162e1d0858a942308d450849cd8cea2732239c32b08e529ee1fe96c8919b166446645ef897217ba48cc54912311fae1dc87ea938f1d0453d433b8d8a0cea499c24b138d19de103867691f312e447c457d816224ca1c5c57d0715190e193864296bb3fe424682cd12512b2e2fa8592952f2acc8104a83865a3422510ca21191529a6b9c8560943f10dcbd74a07801e3e424f9c149026e00a24f3ca1f250d264e258976e92a30b6416b81192801243603b847784ae0a02045c05b011502f613882732d95024651284b12ba1022e048808b029602f2048c2fb0117016c05e808b0a2604ec23b89e7024202446cb80bd0c423ffcba789932c8a25449c7929d1d5a569462c890d162925464a8892d053608c466a4993854218840dc81eb043e24b223bc091017a0a846cb862108ee08dc9a39217132527864f0813a93cf27cc05e499382762e94bb683f3063612cc3c482571cbe2782496d34f18b22a0c66a490d8c76615223bcfff02764144bb683f304623944c2a86db0eb618ec4cf8c668123016c23b408b80160a8409f823521b6505c4868091011600a22a9c7670aa511de23b80bd092a1e947ff4679a0a212c4bb6447788ee02f42adc2a109da17b223bc513017a24b409f8476836f06dc0f54477925a0a8405e86210ab604842ac9347063e2e9423b929c8ab724b405e82992a160a8431096452a2a19e495583a907fa002c0a49341268e264c190821f04ae09cc2ad8c4d1995156e09d96d520a25db41f9855b1cbe24bc62c492d943a02f2398c2311629156e5d88d4117250fee8d5931921ba61ec9864021811a09940b68020838328d42c987f10bea099c1f485d881c708c42ad40c9a052459205ec513017a188409d8fff2daa32fc28d8b8b0192158475688b518b21cc466b40c9940e5db205ec51301c60ff417d82f5022613b405e8d972b2a0324161851b029a1414150892d038210dc1fd89e585663fd21fdcdb31ee60f5c53492c4838308ec292800b0502099418b8029038210ec1fd8929043a02e446a41c1801608ec3108495098a10844948c4b064618d40e0855c925b17ec21a8369ab6623520e0c1c116ba2b2a0e0cc2f2c7e30c2064c51301c602f46cb959505f61e6c29284ed05ea044c1fe800b05ba0a6415083490c82146c0a681ef0a0a08ec54b86d10aa20da42138437011a09c46a189e703821dc44f28d99016a1384064436984761e6c29283fd050209b44be801706d208546cf86350aba2e2c51280f92bca24b205ec51301c60bec17a8113001618bc318829905423024ba58a35002a2104520820f042e109c21b8d43017a139c6e086ca98130a84390851301c60bec27682f502260ff400594312c2e146c0a681ef0ed224b461b8427086e302261bcc3707ce31362108498986f0ff40058425086a30266cc84e1199524b658d9071218243bc49690e497d328d44204bbda4b62eee675916e96bb2eec36d9226967b032c6024b1baba2032c5c04a9d84e659ba520c5f504ce0a02503c13b07e61e243bc8fad13c331641968b928ef330641968b7e87e7335c1968bb087cf10ecae5828080b7016c14f82a1027216cc5de93ab03d9097e4a48c310972057e3bc8aed167a0ddc57d405b977a038c14c829f0542002c09c85b30c424eacad883d1001a09f428184e30a2a145c58d8bf32ef218cc2928d970c1e0fe402d834702be125466c90b704bd057e1d48621064a057c94d8e35131a281c356813b19661b9c1f9415f8a4a0fe48418b1102762904b64405b97d20cdc26182f9056a09bc99a832507ce0d24a7681a100b63134a0f815f22fe278454e824d273e1fcc077880b21124fbc85a415f82be104420392f082bf2d7461b8aa480b7130c94d8c0902be016c0408c1d9f3e018481d415f9ea2057c2f293149637038c5de81390b66145c28a850304fa0f44008829f0016188419287970e923e0416787730e1a1c4c6b68347130e09bcaac8cb316360544104813b07a6284c24a8c1d0d6613e437388a316422ec43ed94669adb0a7c09c833707cd336684184ad1621330ebf98346982f2fec5c6837d17b1302674c9257154a1e0460b8f5f18120df47d68c80981330d46048c0697d3124c19b82110e9e0f9a5dec51301c52ab6a968c589467122c24687691ad9137e41896b687cf0044025979080b7016ca0c82231709016e26f83e717a62f5402d8bb889bf2f045f5805b17e10f9eba89469109e18e44188bbd2a022fa202dc0db00b509ae0658c3e81c70a84071829f155a07b2071c0e3198209ac1f380e309920a7c150832514664a6c67b912b21ba3ab466c426b81c633041a183e7053e04e451980e309921e6c13e82f90b66188419286330a4a365cad883d109be004416e83a71eaa1b4428484fd171640f498a826b14ff10249724a3387ce04e407184c90542138c3908f9d1e550f9e09c80e30b664eaa071c51901c61e6c14c829f054204e42d997790c662ab40f683e7140e0dcc7ff842925350f9e55681390b66038c319860f1b2e5de43cd8bf3053e0be426f8a33092a138475b848f07ce086c8094a3381c61e6c09c85b30c660a7c55682f909be0a846cb85252ef22fcc31084290836122c53f83a71466263253fc42903da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a5ca32855b002a04e431786310732006c0218dad15462e9434d86c0845b0a841cc8b3283ab0a841cc801b002a18c4317855b02720a044a88257036e2a5c66084c90c4217b49a08c4b03aa1dfc0a5813b045a24b4bb689e11cbe0fca0eac399059e00542ad81390532542c1408621285a4afc2c182670bae168480a849103a925463ca8a450d81156e2ad84eb277513c614b950a82d72b845eb8b9d2a5e2fd200ac399002a1d3400a839902d60a942f684e9269a580400a816b0bda13c408d416b84fa13bc0b5469181ea29ac684416b87320054a828273179e2544348816b0bfa0bcc5d2842f086a313a4a8c273002a0e64a828675052e09f45e786a712a1246e014826505b91a4628d816a85370a6c1d9416b8d3605ac0dac4ef0bd905ae0db80cd019e16b42ff839904fe05ac27796cd036a07a20b5c20b046a05aa00ac399003618c4317891b0e7e1cec00a869127225c844c285c9042a08346f246918d22228248dc91b019e05242f649ef974a3b924a1ce1b1ce6256c7b1491b92360e6431885f31f21246e1cc8015216a04e4bcf82a10732005485a81392722172c2e681b7099218bc318801b268e408413f8a91046a2e9455147f793de4bfa3d2c767128506d610881b512350fc62d187f6836f06dc2f687a524a2002c50e81b70aca1e5c92b94210732522406781e90e9615f410888830e1e124c1f88c32957313f455c5257943a4eea928c51309861e92922c839068d490e3a292410e1e1c344504a1d836e28724d7c2ff1d8506de0db84e709de4d3492183990f4a15943a689af03d5490eae38b7583c61d320dbc1b705420e648ae41b79e7605243d284ed073215940f5821326824d1c0a5851516ea13bcc3585590e1a4a3c0db4b75873213b409c915c836f06dc2ae8b75174949064f68744a38318e48e04f51ab7a3d42367c92910861dd43678492828f051c0264969877a25a291fc4b923b526c64d88b3ea4673adc1d75217887e352a19dca710675481645a81ff28e1480e0ac9466a3fb08ac359832d1e1523e606c863b11f1479e3c1862b3051477e1969270a3b708a4040878d065a60bcaaf51c181b608a424d832d2f522226a3488530f862224b3880f4a343181c1455177a18e1cb48584aa79c4e2a9a8a8d53b29213d3eb0a85c29a5b3d3cae98e189a370c9c68d4b4b8d4e164255fc769157d2646ac98f508e7316ac39c9390904b1adc18a89908c1300c4ab4452b8c1214ac26c882508890dae5a58d2d06d535b61088d6ca29b0e8c1cf8d068c87020432150dfa08a01847d143518f160d4286dc1e31dad08b61168baf04563352866c04b216942fe276843aa1732e1c1be8bd0a16f1d74b1450b58b5e0f42844c63b1f492bbe57783d0a00f401c8bb506dabba04e2803d1d32ca6401a829d053082210148135053a5e2101c8254abba0a6104455d5053a5f2101c8295043a0864c7420492ea845b08b41198ba89f83140c7e050378a2a0d1a817d1bb0812466a7fbc3b900ae5b4a131c5c104c53e5e7cb91891fed32fe8a88a608e8f1d1c65f502d85220a92673cce70c56338a3a3c7690ee21d1a815c2112e8e610a814c7131fe71e5c3a348f791ee0fe27cec49301723e7410a49f78e2627da7e5c373004d3eb698a903d25ca5aec8d54d199b2635541948d1895032a049ee47d18fa24e0a7d3c0b9089d3e7e12b83e3301250344be4f9d8a7211427c8c01b0e5e3a3a7c0cc45299230d27afccd7282633d22a9c5530a013d6614081cf2029270e4e18cb88f4f16943d34f55a1d64cac23392d09ea3073c1404f2ba4ee400420492649e0b169c48a4eff9db647042cf91c29db716742cc85972389000e30380029d6f179477f4e9984a258347e54e97843a30b405b4e7582024e024bcc29b12f1342614d8d0904522d124a0cbc112822fc26b6c217023e24a26a1c22120552dbe3ac8b6e9a130a6c4bc8bd699b311847d34ccb8452121a65fc747206e45323e5c8670f9532ce905809f2189313689d846720c124f649e9286986f052ca52493da5b248dc904893d25ad2f4e07d812c949711cc42749798462292a4aac95508a10b5616a8978956750645c24449889239d2554d7b917a52a5e14f801494a710a420d848c94031d9c97747319106294a378c73119a912163bc813a88b318bc39c4449955211621f4c0b51b81097661884b302bd005600a81c1827213ac02d40bd8f6e001c04340938b3a5d542f54015986e13ac61b80930d4e005421b8c370b620a841b44093802a024c04a82710de230dc2d882a1053218841fe800b0a32144c2728f050d2a18bc05e8951152e070436540bd801650948078ba504ba032200acc370542002c62683e9002a1a9c289869909de0bcc05e82810bea112205ec79b140100560058c37189a0fa415085130a0a13bc02680bd050217d42428695002912166f386c6817b16c4150829904ae09cc62580bd07c610ec1f3978d1bce54843cd866f146a0c7c2428ab2989b30dc50f8519189a0d9471a851309de0bcc500c25707c63d6418c8a00989b30dc28c8a1f00163c14625c6950e761cfc94c46f1949a30da288ca252f3a03e21f4c5fd0a221bc4140843b07ce02f41f48edb0e6d30de28c808a95074b9481e91ab166e4c52501ca0315c526ee061807912110cee370833a8d2f2a0c4dd4677842619da1b2c2470d2d) (ReplayFast.packedGroup 6 0x3b4e78b895f261e083410981eb1da63bf61d38f5b06e63bf2769d595177e3d6c6cb49af87c616e42e589af2a3d3b362338f1692bf3c5c73e85a9007e3b3413e82510fe6208c769930f08ce4c741f18e0b1c1a257c2738e1c9da73c5c7668e7d0b5200fc12887f310464c7414f83e31da63bbc17f82bd09ce3dc298ec3a707520b94a8a4ecd9d9a1eac78b829f08ce3a1a766c29f1e2e16a43d593950ff61edc3e7930f04fe09f41f18ecd08ce37ec72b817f27663c72987c0bf14361eaa985c6db2be94c16494848ca5e34bc489b5301886a0d72531c3b700ae100c531452f9b46570429752fd82fa05dc9ef52fb877602a4a2c52f788f24bfa3d3c03d0f4d028e02880a30f394bc695281d321d949b6951926d26594a0694092a2a1c7074c87147d182061f42871d0ed0e5a43ba7f4c2251dd53eee980931f08be438a3d3c7a70039233e20888ce9b2b36547f48d9508223eea947c80b1046198c004462d8b3e18b434645c587721712931d27120323f062338fa2856318ec1584fbf872a0a926a1c2a10b5609cc00a8621275642d400884eb1eb609f4b248d430bfe5bd42e48fbf0f2e145cc358713130e0c745d29253183630842558b309f7f33042648e8d1842306460f8bff15d608bc6a04d4389d61e542f992be8e5f164c397898d0e95342646b8910889f43ac23283db262a0eac97842538b46094a001c5a30005110e05a8929089d02f601d88f52b3602f43fd43dba376168c11f930508be115c22d860507764c5496890eb009213b421484e309d65af489a9321265a00ec47a8bcf0cc21fcc22187ef111a1e7426b804f09ea0f6c57792f087ef04c41fb4c4bab36001ca7343f7885a546472d814b07ed2f3ec2d93828dc31b8497b4bb3877a498a1fbca1b07ed2a9e2cd975292f31184bd648e788363f02123c247189519f63b9867c8263286c098480d9436239a3d7c7970b211ae60228bce836b0c940da4575878e2a9a0dec1bd1765151e684855712f104661138d42816f046405b45318abe22bc9e793ed1dba22d446e878f24921ebcad193590c4a18ec25786570b2e240c12085c1101a4d8406c891f2bf60e942a388b711821ae422f88a50a620ef42ba499783be286c4cb40e38466038a2c5c01b1f7d0d4e1a9858a9b634ec46d84fcd8e423f32508c1df142127362d689cc96bb092c5ae465180821942589c0471625295e6ab8a5692331e1448c46878b4e1a1a58cc3fd163119f633e928ea57f4afc3a6520da41a58c297cc1c50e3a5dda6bdc4b3093a35ea299c45f292d080629982012aa14bde36288349d0307ec74052ef866e1c62975c3a30f021ad43b1444ba40a51e21f4c45107d2112a964c435272111562308455260d2b2e2fd8acaa4cf1e243c18d92a087140c70b50038442088c1128ad695772aec8214ffd9ffa499c20390029ffb10142088ffca4a7494c85481d3221d3eee7dd840b1f613856018803b1f6d362e07f8e15039528ae5158d8b0f26354a962c231297e1a42960cd4f0976354295bc29f05f5462e95b91ad0b36462a95bc59d0b524b1295ac2fb0266546294ec6dd278d3f2601882512ca61fcc2538fc89cc71024731529980ae10249c688c8a527106c1e852918772070a731c057006218241288915166e25bc11487f30f12398cc284b3995ee2ce41bb8b46a50f10442ce803100aa5bcc45c87f509664f9293ed0df2642102497648cf81de233a938d2d3209a100c979526d8e5a4caa931c24528714976987903b881e40ea812d6f5204a17fa7f9c16d06353b2621a84c2943739f450d85171d91286e7648a1b0752052c28a8347174a3ba250dc29d1d9202fc27686591e2e13bc3b983a705423fccafc87fb10c23b5c17a851504fa09ecaa58a1b18620f5c2f28f76a4af1db410685689d9313bc2768f17017e39f4150829d2bf21fe446b8ec909923bde1fe8cea9d933c5c73e865924ae3d8c7648f611dee1cb44ac525788c23df284ad09524a549463c187910701493e9278cdb07323062927c395072630fa925c5932217099c8854d698b6235a21c6c13f046a002c1c6943f282e033c37150a7a62a40f48d589632585279e4f3924ea04300dcbdf49c1848e30b418b89c1005125464a88632a00b05cc4ca490d8972179406c9831121a205a7fdc8a113d93e4605f828305491aee35d8dee80e701cc0e74f358b963c6e2d693d69e1f05fc4494ee58b4e4f9a1abc02f1acd0afe1ab82be9bcb57d4aed95fd2b3a492c75c4dad81f604aa5e7c069083e025a548c5b3086256c24b3d39d12cd25be2ce8ec7081225ba535c59d12de3cd250ec59d0812015c30446778d8a3c6a1fbc96500c6003433b81df12e502e605c8a6683c307841fb8f4c902320444238382915728740da81d50ab600540db8c4f1e1e1374262847108f229ac93b900122de22ac9324a6ba4ba3fec92a9167148b611cafe4a1d836a07542ad81b7143a3c3c6274a1d83aa06d4802801524fa156c0db91731d8e1fcc3cf8c4f098a132423884212bfa49a22f6c45124d90c8e85383ae845b0c8c26441b5845a06d45d2839903aa5fd20dac22d03aa0e6400d81b70e9a1a8ca82869b20a2163c133872f0e961dfc0da80bf12f219e42b088b526a65db4a7189e0836b0e640ea81b50e99163e5e79347064108b62c781d5836e2a5c26482a10bda08b40ea82710542)) (q (ReplayFast.packedGroup 6 0xc41f180550b82182c192808504820e9c1d48251122a5efcb0f87f30fea1b4c36c817504521ffc3d183472bf609841ec805b030a06b4b5b8833105e207442593ed03e60a0c6938a5f1f7e0a1cb348d54835b04841f187ff04c218ec06c95fb104601540428241056a198c080966b05f20a541c9805d2a5e382452f8c3501821e7202ec13907c60904142828706a64bec02e81ad1b7a0eac6df418582ae08a404283e304820e9c01181851a4e297c3e993cf105e4fb4b2c8285056d221673e860b010a04e4aee83e30b8209044678f7d1be23d2476383bb0c0a1fcc44287ef0cc23d9a467c08502721dcc10980b126fa15e4784488589c604e23dac085307204e234bc21907c637fc7298dcd2272233c723460b84321674aeb45e9838222144a182950f6a495c04284c308e204e492b802b09c617a41d5860b049a39f2305c3e302720114468869700aa08643f9879f1eee567c79b45e98272012c2f48e7d1efa102c0158139008a17a43058696928704e402580490022003c1d383a905f238bc15248d18272012471148858f6a0ea428b90368f6b1ed404284c91ead182e10c83e304823ddc7c28f671e923acc2ce86610206182c97d45e98272012c0228049005608641f182411b9238b47148dff1c32382470e85990bd2182c33092fa8f6b021466046fd8b4e02f234bc13900c237aa10cc219092a02143b6820d0ad2330210cc27d0431102e22f8e448433102c10682130dfa079c10c827f033e1a5c04283a91dd22c6c7ab87ab8a2a132237ec1390b5e02149d546978816388a2f4c1010206382cadb8e1c883f0a7c2648d4321b2145442f440b8272596c042c41f04fa04e43da8085135e37442058e73143608341098e8311a23a1c14e86fd03d2106220fc139086204e42178b2684371a5c5548bec810b04e4217840b11a21ed450d83fd07c626bc796824d0fea1e8c10d85c10b3a17a40428de90c9e37ea042c88511a20ff41f1821b0b82107c4d787b514363cb43d580932daa09343fa87a30b3a17a43fd87b70fe61ffc1a0829d02720154b0f95fb04c2021406c89431f92193c20d8f40928722142a387b5017e1a4423987be8437102c44281390ef6086c7ae841b092213823d5c9af164d107e20581390ef6086c3b683a90eee1eac20f8491012a09ec4a1959713dd1eae1f1825705021ed450d8f2d081623441fe813907c60ea44af859d2f7e1b4c1a381750836587c3d5495f881622147ff8f5c91a30a843daca9708161ed470d895f07c638ac5438e290b8257a446887fd1d8e380a543c42f02711ed64af83e300aa0ff40168a97150e09f455580ef010a1ee43da88d10fea2acc7c5944b1d052ace1f180550b825bccaf48e869557102c7ab4a87827210bc4af8077164d257e205895f1bd226be218813892bf04e44af841f1b922a5c2328dfa92bf086c3bd840b0922250e27088858816495a3d5cdd11bee37a46fd8de31e5a57fa37ec3e30b82165caf488d10ffa093c22b8e708cb317044b4440b885204e21ffd0032e7e2aca17fc089011e00a209cc139053e04e414e8bbf1e2d04e64af829905fe04e477442ff87fe3ddc192895f1e2e2214597840b0cb20bfc0cb87aa85ff05d40cb80bf064a083410983a903ca2a5c37e82f321ae0bfc2f2813a85ff0f8c1d383a92e823af417f8cb88dfb56dc1068213017e079419283a707522a5c37e90d7027632bc2f297408dfb2a5cadb820d042602fc0f283a707520bec657867505ba007c37e862f26e61144a6046fd874e0f5c74d89488cb3221428e840b864a0ffc4af86211e2e083410983a90cb2250c37e8aab017e26bc17981e50a32563c20580cb166126be27786fc928719641928b2f12be3c5c1f183a707522e941798a97151a546407c840100d2179477a8ec31d560bfc1a58d048cb30c94597895f00360ffc78b83a70752196405f89af174a2a5c5468eb128ca03e4205840105ba179432d867512860bec95a8a8700d224747a249af874e0ea437e867505ba2a5c758488587fe0c944af83e304ae0e9c3bd876d041a0ea43bb89af017e2bfc59c8cbd0da61bf4ad386750d3a0b740088019269222141408d2d07c6399481083fd012d34b61d3815e997b0ea4ae84b39ab6e0ffc4d780bf064a3c5c1d3820d04260ea40ba8b2f032e079465e8095138a32bc78085e5167132f6adb83a707521bf4ad3869d02be32be7328e3b02523be257fc95f07fe26bc78b832507522bfc597819705e61474bb54b2f87fe2c9e23b83e295ff18841f183a92ba21b4c6578e651d7a408417f840b15a62cbc5938aff04564222657c3250752574437e80bf074e08341098a510d3a07ac0af49af864a0ea455586fd0cb20bd4bb5495f9e2e26bc4af8aaa950f10049c98e6a935f0ffc78b83e3135e196473e87ab007e286c7148e0b1c5638b415285c10cc60a0c30c95e2935f3c5c4afc3a7017e5fbc3338d2c87ff39f44af930f07c60e9c1d483ff1556383c32c8e0b04fa383417a82ff1dce32c46578379002a32f21ffc3ff04fe37c21ffc27d1e2e0f8c23185a907523b3476985ad07fe3bbc7b086f3086a17fc2e58f4108062a1cb0f43ff9da601dc78b86f3135e2a5c9c885cb07fe3d6a4d7c6f30b5200fc12887f30ffe10d49c895c50b963d6c2018ee1135e56dc7948f3114ea39027adc3e30b520ea4b0f8a871dd1) (q (ReplayFast.packedGroup 6 0x257e1ef8f7f05823e1c01e845b1e9602c46048f3912be3de413c8e9d07ca21b43fe88f51cfd169642d8e24815f02c405785a490b7216c2338f1909c63c647c385491ed239fc5e7986487cb15342a583e491233db4269485b87be3dfa2d2cea930ce3c3200ec5a5003a4f0442d8571112113ee21084fb0555257e200939891bf4e5c1ee43df85322a5c1508f8712be237c2d983d1005639fc1ef8f8691bf0a6422e8e691c2600dc46f445d9c4a11747a5495f853e2a5c00582a11f0e257c16084c308f2389473f8f191e7261a43f9879f017237cc6758401134a3de24afc2c10b660f440078d9f099261b45f943df9e960f7c75a48df9d523c341efc3df11bd21d620083dc87bf21d4c3340b98a9a152c02b840307bd02d605a80b887ef1064b11842d07ee15e49de869d8912132233ec76f0cfa0c7a03fc69d0ab201fa037c06f04ca257a4d2c5ab0c2256cc76484c908fa11ec3cb80b90e72367c38886f4933b40c4824845f1f412656117980a931f0e4ca0b498d8016023c04483a69317002c2408069074d06260408229116622d43ea9353031207fc3054753872a1d4c8ea838b067126262568938930f1e0ca4d493fabfa015cb1e45d98e1e1cf4a81405daa0a176402e42d5927e0b5245cc8b91d3126165aa8b7715c62da444a8b469307069c1ad472fa0e64aec8c0405d80ba1cba344c05d0d11260602e900492ff0174533497d80ba27024bdc05d1ad1078602e81e08173017405c497980ba26524b9c05d15711ce602e8738904b017441248f780ba23da4afc05d1d2d116602e845890bb017442e494380ba2c4a4a0c05d18290c4e02e83129203017489448d180ba404a467c05d2011222602e8f2e910b0174616483380ba3d3230ac05d0c2914de02e8536905f01744e3480980ba296a3e9c05d13b11ed602e899c8efb01744d2411780ba045a02cc05d00b11dee02e898c8eef01744c5477380ba26223b6c05d130d1dae02e89848ec301744c1467b80ba19ea337c05d0cdd1c2602e89808e0701744be46f580ba25ea375c05d0ed51b5602e89728d6f0174375410f80ba043a34fc05d0d6d087602e821c8d2f2a5c15246939ffa28da2c2c6930b0a1eba349c05d0ac61c443d7897b0b5a1df2073c05d1202007c073463f80ba2654149460b8452532a2f4c22f0c72036c44483ae8bcf05fc888450fa4de4c6454186db2629102e8c18ceb25110f8e69085e5096a42da1d4c237282e542437a81ec874f017411a89d4873b08e4404439b87262cca099d2ef2e9a04ca15bc343070e084a155c47904b50a1eb8d8c58850b25e498b425988065cf210cc6a12f3d084e00d86c506de434cb8682670d3e1a4c523420d8096592a101c089033d06be1c7902883330e944c741858112023c0c94139881e4c6a042c6db227101760428175027213ac276805d030a0bdc0cc84e31cfa39344778f6683333a2489c8f3d12c1061609c84ed09d61dcc3bd876d041a084c3bb8185027213b4275820d042607a477e4185853e0a740f3839a810b021402e813909d613b40c28ee900ba0ea4ad78ba4830b04e427184ed09d608640c281af1cfa182c01b8f771f0a06647b341af8432380c7148dff1c3a38b4c318661035b562c71e419984a21b6c4d9418580ba3ba2042c05d0432566409c408381421814a2c405d80ba13ac09c405d8bd239f402e808304f637f2041c3a70f6a3e3c04186070c0a3aec3338f52810708647c68ec70fea1e8c3f9803107c617041d395e9010638b422f8f53010a199c75d408587c6182c10c8f8d0062015497382a9054e3d8c76387f30ffe57ec3cf8139073a3d4c1d58f4507722874b5d95fd1a2e055c11494fe81070f8c02a81390482286c89c82971d76233c2718f531eea0eec054967680bb017410c8f7680bb09ec6f888851cfa182c018818500ba020c09c82510ff2235c76a84e309da392a041c41100620f8c02a85c10c163b1c3f987fb0ff21fd43ff87cf0f6e235c3d195fb04c2179c04280830356066468e41ab96920d0c58a41998c5615b2042c325010206640d583af10a61f0cb3280851ead06ae5ed8343175106661a283410275021604284c90a2a5054002405d910a061420484111cfa0f8c02a860b0bca1b6402e81991d8e539c3f987ff2bf60c9447781ab0682335ca4e85f719ea213c287889d296233ba0d5c3a917b252742fb8bf5109e227428189408333017436c8885030a179420484111cfa00c41f180550c160c941d481ab293a06645e08bf529ce17dc427889d2962140c5f84199833204e20d5c5e502722f640ccc1991bfe390434b805b0756102c72b405d8db222140c285e51cfa00c41f1860b064a020412887f30ffe57ec0ab805d168e0376591897e80bb0f8c01882510fe61ffc13095fb10461ff436c80550b8205f40d68663020259ac06e8a730766212c41e81ab054e0aa402e41ab84a21fcc411966b02021fe446b89591432381a06ec3e304821fbc3ce82590c7e0a1c38481af01ba36dc0d541ad82fa0f8c01882510fe61ffcafd815704c21fe446b86d50db201542e08241073a5adc419882f1062207442583b314e60a1410181ad0ec20aac68987b30f3a0694703420387c609041ce87ef0c7e0abc10188bf0e061a32142c3e304820e9c15481ad0fde0a1c69741ad873a197c33088bf1b8656dc6dc41859cfa) (ReplayFast.packedGroup 6 0x22f674f94ed1595037e06f8beb093a2b8a44bd5d101f212e454645eda2221cb489b45b594e21dda1d1c3a3073e0e8468044d986fa5322216d05d222e119c897432389b22774216849500ee16d4ab7829d2b5e1d3484a8cdb19fa0c8c59245b589b242a21fbc29d07ed1366271910f2c4616d493d916f13ba49e4b118579085a49d4330810311ea561c3f98175111a519426c845f0a5217b2448cab509ad223e76387f30f3e4a62160c2c10d2a365a39fc73f0d3d221600585770b02442a01cc039006600fc7ca43f5976e0cb41fa4879af1e34c243ad3170e5a4c62433c1d52a09216e1328ff2904b28845ca95ba901b295460d40bd8b3202f23f3caf716f22d1c5aa8ae30d622da20b0c161145d1f4642a83a685970e1c16582f88f8f16fc81347418c2a4bda39ec3891665187e031849289fb1a7c38a8888897f11848d54483a61212fc98c42d780625eca09bc0cf009901be275932e80d701ac03740e78e8613ac14e8fdd052a1d0c33a82e7071e0b6cb07813d05ae1d0439e824b09fa13c444291a30f8e039c13c88250c3e0c6436681370501039e24180e68f8f10dc75844fd8a2e146c26444f18aca08ea1cbc4fd11a10b5e173838f2b4d04f61cc86a3027907e64c69768827b04f45244155942e03ca09ec4f12c7227c405f8abf0d3606dc33a824b0d0604f416d82d7119e583c008801903f2087c2ad81b5072e4f542be877f02aa1254a988cc11b8214141e987c7132635846ea8bd68f8f54c46d897891e16214c42886b3116e23743e384b11a6a2da23e3cda516ce326c327924882ab06dc0aa47b381b24b120aac1551d5a2c7c83f8c60872f08b424784e12f8104f633a82e3027a22aa0eac2a11e76075209ec13d046a0e5ca8296cd13e228fca0487610d1201043d0806706411ea6a0496cd033327c44c64029805206623b1c02925d51bd601492fc8ddf00a466544878052121a1a9c02906a51ade01493de8cdf00a4a8645a58052348a2a6c02926d1152e0148ee28a9300a468944d580522852269c029117d108e01487b2880300a43f34205805208121f2c0290f510f7e01487c687bb00a43b143a7805223121aec02911810d5601488bc84f31d0439e869e84ef0e5c40a41e7846a079cb288211131a503212dc795248509262628a0483fb0194a8c41f982ca0e9a0f0cfdf2baa2c420eed309260653d489341378b5a19bc2c940b983ba0782057c4fd055500a601480af084a3cd409b40af81723ce2014c0b904b604dc05781f900523c1c2da9362805302e40578f3f0052103c6758e6c815f00a4057824906aa1f444b1835c815f09dc0fe80af005204dc13c83dd1dda3dbc53a84ef1ca90f7613c81fd12c600a213cc27703fa00a409b8e851cf210042778e3084ef00a403b80af13420a020fec1370fa207f42728f1483fb1f4478f80291cd216740578edf03ee04dc3e8827883ef05fc74540af805204dc05787d11e3e39a42778e3f04ee3c54c299845112d02be7bc813709de00a413b80af08020f72057c029081e33ac73c40299be600a409b80af04920f7c0fb98630fe62234c2981fc815f02e409b80af07ca13bc72143e5805202e40578e6d026e618c3f9888d30a6139479940af84b610dc1f24029815e02e412d8f3f06aa37e4742842100d201042d48ed1012e002c0568e5502ea00a407d959a815f02e409b842309d60d747838e69086e01a40578ed110f238fc3fe98631e3d108e09b84eb1bc10f9605683e488034d7c48543e580160f942118041080111760e48004815f0d7412d800b07ca010405784018dc64e6c28b898b09810f9621180692c6d0f7609b85490a96242c42c87ff111a135444880fb1c6e356c17e8311080104c6406813127361694a8c42c185821d0c1ee801b0fd10b066ab852505810f764bd873b0d6d0b063f485ad2722134c2c940b981723da413bc4e5026d02b605580ad12fd07f627281fc81731f4405c813704ee09e62778e3e84ef02e40819853111e219c13b80b906ba0ff4980843707b909de1f28e9108ba0d7413c82c104ee37847928edf02fe39a42d1959a88bb0f94748854d1e3e57f41388de0880357ec71940b98172614c1ef8e4e8173223c433840110ea0f9409b80b908ba09e42778e3288bb39541aa95cd1d4102e605c83df1b9d1006200888f10ce225c3fe89a52bf23a12160c1370de64b244bd852484b70f7c727885b08ba265c16088df0dde3de42008f3908f2140c12d46ef88ba04dc37a800b0ddd26be2818dca934b02e41f28df304f23a724cbc2c10992216e54b86f488bb117446f46f591be38942338f7e8ddf16b4308885b2b661bbc39b873b0de9257e0dd850c91bf1f4478c43df89de04da1eec3dd07be37e2448c66d02164ff242dc61112f61b1a3e8c4eb026d100620088df1d25134e30786b6826f216c26981371c3e216c269895f1c023e1cc2e8e0489a70b0409b887709c61f447b48f8709a6225c3fe98731ef11f464af8e4f132e39fc160813709c610a47c38f690076152444887d1039205d472d4997826e3e1c2a48ded179e374a4afc4ed026d0f7e2a6854b309d04de78c81371cfe0f7c7c38f7f27d21fcc675888d08063ce426982c107be3dfc7b4845b09f63d2a09bc1371e3116960328063132d04de2d2800b07be3dfc6f9895f1c9e116c7a580b10782076c0ef81370dd5)))) (q (q (ReplayFast.packedGroup 6 0xbc07592f5053a0d5a075c23f00ae034404c95c8815300bc8d991bf237646948ab915323360ef408186610b7e02a4121892a80f7028c9be859509c613b427595ad009200dc03d9047053a411407591b508124662075d37d0b2a138c27684eb2b5a130417d862680f701ec05ccfb91f9e413c01d8661209640cc3e3861880f70a7403d40a58812101c896407b877a034404c80a5020640bc11f802f04a21fcc3fd879d0f9e01ec00040a5a272444433085e1205d028e9be859509c6577427684eb0146072414e80b92645028e27195dd09da012401b80d10132014697991bd264644dc82683b900ae040c01d8908806f106c27580a309da230401b95dd26fa165402880a5053a25fc997904d237a198401888b91ace1fcc2f6888d02062244acd40b9817203ac87e8fbd0bda255a075d6eb237902e68e296eb2271029620d803726fa15dcb49857b0af2577446084e30146140c47385170a2a237c1fc80e5014a0eac23f85630aca570c4048977017206dc90c871f042a23440db81cf254a03ac0db81cf0d5a12541408337064a48ac09d86e7130a476c66b40eb85020cdc14b831503c10296473841b006e4df42bb850307f2039400b96930af2012427680d1014320cc11b84890ad24ef42474051883600dc9be85950aee577402488c109da138c05184eb265246dc89993270076014428181cf11be0fe48fa9049009e005c47a87f30ffe57ec0509311117e36ec37e89152f7e03440be80eb0392152470340a1883600dcaee84e30146014428181cf23ea230499388df209246dc275932909da44cc47a87f30ffe57ec17e88e726fa15dc1fc80e50a2a5a4c2bd83ab08fe158c2b288d12b8602e43a6921912ee1f02028c4e30146106c01b95dd198213249884037806e0a7c052841b006e13b454888c109c6028c27583bd0b660f44007933521be0144838917f21f246fc8dd960b020619842cc87c9111a4e0c26b852909ea367c0e791a522860284220848280a34cd41e9805122224a9c951810311ea359c33085a70fe61fe4acd888d11ae4e0c26b8ed50e0a547436c9405113501460289139265a43bc0818cb480a34cd41e985a703a2040c02893d90f9a43ac3fc8ec683a3198489a891d0382443a028c661077a040c9c4960b26ee04ac94081d11c4205dc76387f3111a560c9c184d70a5254746cf88a321aa01441ef40a5883600dc2d983d11522230427684e309d646cc99090df22623b1c3fd87cf014a4a8487281d3000a05fc0e09274814b0a7c01bc4e30146106c27590ed237a4cbc991866109da44dc081803709ea616c26b403782060ef48de8037047e073c46f91f9209a015447a87f3111a070c3ce9383244202842949601260d028e4bf84eb014a46fc27181dd014a46cc1de841b26fa165446084ed0ed219848d591bb21f239ec7e7898b04a6040c017860508e20a748bf82970e5a3bcc8ab94370c5a2394475824301520734326864b01461e743f787cf0a5600042de86f4814b077414e841b09d61da427184ed118207749be8221075608fc2ca83d30846130405283572272413c984932d249a040c76386050cda16ec3f9442389d6106c3b484e309da23040ee822105f6108c313c6210e9a4c848989325208a4a8493a872d02fe39dc28e8bb488470eac9be859507a60d5c89c904f265a49ec081937e814b106c275876909c613b446081dd26fa08841d5859509820ef419282b5047e0f4c1ab9139209e4c247c1932d254e040c01d86052b36381c128817d02ee07343f987ff0b761994028842310620c34afd826f23f5014602880a5121116ee44683bd0fde135c2e084f5039e47ea1abc3bd047e19842f09111201a4a5c9518efb02063b1c30283570fe61fe43f787290e46223446b85bb0b7a135c269889d2b36547476a45e1922223b43fe93e911ea3ee2260c6210e9a4c8489893251eca411498192a100763b1c302872d0ff20fc446b864d0c961a342b686af0cbe17941aa84d30dfa339c264884b113a0cdc28197a9149d0886986937d0b2a02fc1e98e15207a4c64895825106ae19840818e070fe61fe4396959b0442223446b938309ae3b540d4951d0fc20762241c24128b1094e20d88e709810776271876903ba4394986845f07564c0a0eec62109d6106c1e988c1089e3b6c27693350ed20ef40ee8503039e094c22f898b047e512c3f987fb0ffa1f3c24185c10bc20eac81e912b2712015408189128bc308fc1de912720664c241ab86610c4e1fb2241d1f3075647c2129c3bd266a43747d1905f21de41c484283ab1d8e040c11f8bcf00aa5e0c86a41dd8c4213ac20d83d31182113c76d84ed266a1da4129845f0906262c0ee903d075640ca0eec66112b61b4c11f845f077a13b4271841b1d8e1fcc44681dd09ea073c6b386270fde149c2e085e102ea1bf4880498ba3560eac8d241dd83ba135c1d581032255094e3108edb266a417c877907102061984acd82531123560c0ba88908ed3106c3b48cc092ff106c35c850911bf56c42bb95bc8ed3106c28181cf1182145c3b483d30d72113c23290711f464a1c84248c5aac6199c815853c8ed30a7420d937d0af2012427684951982140c4738aef002e0394ae18489046e11442b4848f8ed2123a460c41b0b5e172c85a85ff001a141cac948bfa09a10449954879971615821fac3f510f1) (q (ReplayFast.packedGroup 6 0x43d2211c6c51085107e54b84c28833094c3f744078776020a0c4c4b70312554a1fccfd319d640721fbcff9091a19cc33a8d6c875726cc47a436180d2187a041c02d0b2e020a1abc6db2d8d08862e58220863f1cec39f43158ca64f3490a42d385a6347c25b8a0285a712e425a8b2d168a0c9c57042538d5e1c04342878106aa23c2110c4252d2500f601f8ab6807700f401d9686831708840c59083050e33dc6e3971e831753240c58c1f04462c7a110cb1519ae31646e38cd4831753246308f4f19e904beb289406805700ac28a93ca805710ac264812f005609f421585af10be0f4400793ab052613ac0c5412f8a0609f421585af0bfe130c015822110ee0a947df83d1001e145c9d582530b92571442f84950bb604bc37f82d2825f0e1c1ba83d100224eac275812e85a332b45868c11128a31f2097c3ff05ee5b8415a884102a204bc16883152902212c428883d11ba194c18f862b18250c7e4c18b01118631fa18accab181e454463d42d187fe3d3c4c280d9059a604ca5388530f86032c623860b17190b363c687871b6904be1ff81af025e261461d8d2f0196069c243412f874a0ffc31d82cd16922d0cbae812e859b0b3461e8c3511f22e12166c0cb2a5a121c0d38d32835f322c5818c89191a3014639878901965cba097c6b30a9902665fc8d8f01022dda015c4eb04fa10ac2d785ff0b9a1724b7a885f04420f440158013002206bc2648517025e1c843a6879709c6026480795d124f645bc6b39274825f10ac2d783d1001e21dc9d584c90a2e06bc24a84c32eda094c841812f164906be21585af2b8a217c11083d1001e21dc26482cd06ea540c0d794df0d5506be21585af044221dc42f83d1001e0b341ba95032756132426182530a2e12540d78b1102760b445bf91db18310b462d7887708564eac1e8800f09920b3413e95b10bfe1734110885f06ea540c15280130a2e172c2dc802b01960b441b382d38ac61daa166c42b099216bcae2885f04420f440078877059a1aac41794df2a050b3613e842b0b5e56c42ff85cd10ee4eac1e8800f0992130c12980130a2e172c2e485b92dea571442f82210056004424a85db059a032c16882d905b60c8410b902508a2158c9d642d1892a403c5d290571f32419c93d90ad20f6428c84981011126015c2d188a7077257c44028157034a1bba166cc1917fe30841178f4e825f2c8458a8afd0c5604ba129c5ff0b02257c286845104224092110c42b083d07463078776824f00ecadf808681d700d4adc812701822422051c4ad09562de2037c06f1362028c5a68b5116b22bc4767843f06fa119466440a3893a31046bb893b1af901be256849716c22d045ad8adb16c61ac4579402189c613ac01b81d10016330427083cd0796008430b88c52c02122c9828ff905a6377a010c03703a233042708a97005e13ac27184ed086210bc1e683cb0a32146cb028021042a09bc11080a301de1194bda806f1e0a46f2051d33513a243b483882510fe643bc07590cb21d6028c8474221a09a11947d14215a4f21194854402180160c9433c8091050257cc17b802104762d74162892912f907460e885130a2a145c281802f07fe07842388215044226145788b5715b22d3c59f878902b20cb41d98023109e04943ea889d11e6524ca8e893f304d08862598d511b1e2f8c6c08c472e460cb41d981590196213c06e889d11e65474c138a6b20e1085625684ab13090786289851503bb145c2818b5f1af62d3424d898483a300dc276802f0a1a19140f68393006e28cc674411f8a7a49ac29d40ab8eca15a2054c7e716ed028681e8a7f262901461ed932a805f0144050829d04f600bc27696cc805f0284137802f08520a7400d8051009213ac01b84e309da146c2898519079602ac03a888303a2047c15081dd068e0b3405441dd80360b44054cdc109c202a20e8c29d00a2006c517408b81161d32050c29d00a20124275801b014210a4276802f015a09c417d832307ee1ea475884c9098614543678ba48143074427680a100a20724218937d09c616548d5912b2dd64c320e8c4ed014256b427180b881430a74028804909d613b405596cd05f60744218937d0af2209c91880a116310746275829d09da0bec01785131ffd02e6895926f261a40f498a8eaf2631014602484ed01a20a7405c84eb00a102e621880ac81331a7c1b0876c80a300bc2718513009202ac2148037083203441508a530132014427080b8815702ac7f240eba5da57fc99040a981724c5a051c5bf12d101ee8d890f7235e45ec54a91a8805f00dc276937d09c615e4017807b2432595c3b880a3053a1fda051c4ed053a1a7203dc29d09da00bc4f8937d0af24ef401b84eb09c6156c051857f0af656b403d848d017202a46bc40b9a5364c348d593190cc21782054c4ed2d9a27c427580370a2e14541d482370ad201d44bb8767015209bc17d40a9a48a233c287831f112e3ff4918407bad9a27c42bf807b0992145c28a83a900ea09bc41c82fb174a3caa03dc29d2d9a27c426483a900ea09bc17d8ce6805f106402480a326fa165427184ed09d656b401b807b005e02e4822402f87b600bc89c9131224243e48938661077a16fc763823f29dd00be14b80bf005e02a40e892ed264a487498183b900ae03ac05e84572de603f407f817d090e23fa0e8c103077a) (ReplayFast.packedGroup 6 0x93c3fd87cf01e640540ba81970d1e10120d8c299140903ce0568a2681a318e43c79516815b0ff480a827b1cc21f3414e8a0f01e602b4020800b04e2034475881b12b5e086c211966f1086064c29386a70ece523c12f421b87fa405413d87cd008202b40798e6104e2034475881b12b5e0a741798675012e018c150800b112e30e46e0821b140612846ac8d1b17d5086e25c849f043506c60058b191b321dd4421947b09722942079c0f301a305d43e68405020a0ff480a95730ff61f3c056804108ba0342079c1b10f9a1f5cad786a101e5086e5a08adb064e2caa079c1b10f9a1f5c1fe90152b5e0a741798675080a0414ab987f310160a5c5068041012e018c7588e61017e002c03b87e12ba203e416e80f306921eec9f788811a96086c3548dc08fc30ff480a87cd080a0414ab987f30ffe010404b8067009e0bf498a826323e51f5e80a83fd0082025c03381b11cc21f3420280ad00ee0414ab987f910761f5c24b8ba502765db44f082fd11f2243419747d7817e108ca3d8a5101e64d4c45a855f0a2a31923e6d01507fa04c2202cd5d1b36101239bd857032e2592202cd5d2226101488d44599b5e57e4ab9911a876b18c4317845912a20ed215fc737121d041e08382be8f8f12ccbb647c1834e1c1c35b47b38b8216fc8f647ab8b465f120a4c1491875006e00d92a88f432794907477f8b964e423bcc01b12811dde2e493908edb363c1968d508ed31674acd47659f3633649dc471b8102480c25687d726a6485219dc38906de0b0cb7d8267267e1c6c19d4753a97e48523a3c27d15391cfe353986a8e774ffc0728a3e8e5301346b6471f8446032c2864701895a476a37dc14b0726122237ac12106ea1222377c6a7072a61b2373d4910fca521a366c90319fe0aba364c7851d0254aa362c6f31e363d0c2e485c704f11af628b8cd50d570e4c40a41e7827e079a2a0c2cd1329064e1c382c325de5d3442d8047032636143d041df83be363c1be96ad10a626245bb41dfad5a214c43f822503be06a40d0862b11862e4437f8b5716e212ac2a0846c83bf5ab41be946083b726dcb0040e58d56077c0f195090036076c06686eb128628bc0a5813f0d7a1324262851901c91af60ef81e32a12006c0ed80cd0dd6250c35e827d217d1af6364813f0d7a149a355c1df03c6542400d81db019a1bac28a85130d56130c14b86c48d93139c06681e3003604fc283814b12863b641a346c5a0da09f40ef85690eca076c0f1837109de2dd406686bd005e04c400584e70296250c29f86ab202a4f547ef852c8d7b077c37c856919821bec3698131001603344a18a828d5f2d646aa858d1b211aae09f814b13e6250c072c0e524891a767d190a5209919f614a82fa8ce716fc2e091e88cdb35545ac8d8d295a3642332ccd706f2331a2f4c0fb1d6205d4acd43bb89d613b417c4245885244ba041c3bb048a0404041455b8db646c219cc55b067107e61a081f8815f10840574455897661ba142c49b0bd1080e22a828482c7058c101462d8b324c2a2e2c2410b89170e2568d7a8b77253c2e145758ede16ea215c575085507f638d81fc859b1e4416642d781ce2a7a09ec1d5027900fe01f82d6867b0cf44424049809249f2313c2cf1411187e9178ff4813b02746c5436ba66e0daa307c01b0e8d162e1c3858a8497092c48d4605808a437a2f6c2111f39178601596bc8b870cf492545bd897248ca2ddc76712e516d63ca924088b318c422c40a3814649622d4c5b515121dda2bfc2c3063515de3c8822f1e45112636d844887ab252c31488d9017e4f3ca6d82a487173afc7d2415d82ba0f5436686c90715156e366875283e3534c0f889a68a9b07543a6453b89da14ae27582fa837f06fc3e94021892a0082294c4091e8d0296052911e8a1f169c2d1931e8a1b18ac4c344fd81b204366e3855f0bb6043445744d781b208bc3c898131e9e212c2ed810da79e043414044c18c761eec3e193cf11c20ac432b82570d79125e66b8ef11761123e1d284b30c7612341178229178a2f745ed8bd50e0e1e0431586b30cdd123631d84b301b218a407a87c311c2170c32b87891ae511064e18cd687f70a9434b939087e7158cbdd436987625204166414998a20cb45c64143aba2209407c8b8131162892009c889023500360238013001a1b4c27784e70f56145466083fa80970da47ee400d8026003400780470096010c0a1814d02925db44f083f30992425c256832509de140c4c8848f091a1104931448d85320a7c246448f801a010c1928013008e012c0a1814d02925db44f083f30992140c4c8856309e213bc2619097174a046c14f84970ee2241c3b783250cfa0c842408273091d125ec3588f70a4a4e44247d1c91cee489a246c6112b02367c320986d0d8e3f2a1f9cfdd0c4204ec3bc8e4907e5004e0258047152e3f7428980470096050c0a68149152e010c19285192eda278426284ef20a212545d28a4101b20ffc009800f023611ec50f843504ae16dc24684fd139228d443c861d115e0a949e7837505623d7a246c0d90efe1e6c3d98a690e9a032c4578375279e53241588c3a88830ffcbb689e1010203645bf80cb01ea1f0c470813b17be2ec221fcd27178e0c9c681436d8f3227fa12cc5a904b107f6147836c807300e471c8fc5005a41a20c6c18d03f910ae7139069006a))) (q (ReplayFast.packedGroup 6 0xb941064049809200bc01080c5085260e42718604818b2a5c0248a91005e16cc1e884e318390126062804909da0704271916f21f246fc8d98eaf23750316024802b004246aa024c4e3004201240e0835b07ee0314996802b26310fde990802b26190d6e93b802b24dd031633085a70042012427689571dca1c843fc88d70d161b4c0629315226a17840d6c17f2b3503162d9842f10be18ca024c031152213b401b802f0382176c2ce84e300420fdc05c8429307201241ad8661018a06b477240c5a21e42a406296ea88031674737896a87ef49ec97a852922710d6e024835b221e4484204835686b708fc47a835b0fe50126024927506ae4bb21adc3bd02063abc3ce805724c90bfe164871328760bfa045c6a701150cf625995d085af2714065917918690b46753811a85830f04b4e42b98f22036420042118e762f9a107c00b1865079686492e908be4b720efc205103e0ac20eec00b0e6106c63158e50835f12cc56c417381b217dc4ca81b11095047e0188966817724e415c40a981b602a2055c33d2dd102a631c93c9291500ee01d90f480df036c25292c4802b083c00a86c507261bcc107885f002a1b14176806f0992158c78d85c71e6a172476485ed0b5a09e428185170aca09fc16084e50b9a0b5c18e82f10b0e13ac2ed829d0e520874249817311124eb483595d101f22c6c247882480df083c00a82c109d60a747ee401580de083c78d86f3015202ac00a8f42815716b478d85871e6a1bcc42f858309de5b3427285530b9a2054293823704fa26e451f868905e502a627789f080df1bcc10780bb0b5a139442f84eb058202a4764804b25fe1fdcbe085170a06047c03740a98de6083c13e827f1e3613bc2d684e50b8e161c42f85830b923cd405486711ff237041f48211041626a429f80ab0a4d02a610786f31e3602ec2778f4304fa0bcc15a82c104fe16b4272885f1e6a13ac34185db092a13242b185170a061dac37f81dd01522eac15240a987fe02fc9de9563015207940ef81af091a30c45118d5083bf1504c0380d9195a077c60840a987fe057c168836910a223740548f4f0ca618ac58742d1967e06bc5a38b49043726ac5a141e587fe07940fd80d913ae06bc10d836910a6212c3f1883d05a20d6c3808b9683cb0ffc07a87bd26a61f7c42881e518620da46978c3b128a35c20f2c3ff091e275c0d7821b29450776379820f04fa132478d80bb0b8e161c42f85171e6a3d0c16085ad09d6176c249821717d21374ae88b8101f2079441240bb841e3c6c2e385870de6217c2c185cd0b923cd427585ad12f61394353827d03ba0fdc26485630b0a145ca6e94df139a0c7405d8ba50afa13721fbcff91b82531c1f441dd90be3b240ee97c11f4e4dcc1f441dd83ba138205dc5d901760a92107c513085e10d41fe849f152e10bc21a820f2f82080c95c845725a5083e28d8435084a2a5c2d686f3001610bc1fb820f042212446e087750cea09f434c9613189d0fde2178435091616b402583f70de613940ed85130016128414e83fd117a1e821fbc5130b5a1bcc24584e5152e10bc21a804b001610e421280cf019a11341fb864509420e4c13e827309de27c4b668dc100ea55d21fbc4ef07ed1136270844c894351246f39498889b5f0405886450899122e2898425085e10d42888fdd09425f04270848b053a2afa250c5f5001630cc250842f086a14447ee80150782144c00584250de616b42c48dc1042e082c00a8fdd04fa09cc14e9805189e54141908142894310bc21a84a08fef138497f97c08fdb367406f849b09660cb45a047e58c761e2432b47e1871e537a3eec7d5113a23cc2ccc4232926015c2cc46e5846212dcb469205145918f61ca807e8b331e1c1cf98272a3a47f435985992bb616fc34288c70f461e7c3f786e5119218f41d347d7add6475a37cc6f90f351cee5e89151178d0e261c4873a8f9b4cb4827840925e910762d7841d3005016e3e6869b00b61a6c00587d307323a3a3e9c70f0e1a3fea2a7c13f046a058c498808f0a9d1f3634d93ba8ea318ac40891a08d1f0e3c9b340bb816602ec2494647ab8a1dfc7fc4511952e0b02250c3fd0a26127e270920e88bb426c8c4924688571a9c0ea9840884708ac83e8eea880b06a4065957129b21f743a888a50a69025e75894650016025c41a892900d2620a200c4c12cc90ed62608454857f0364111949106fa097e42984d70f8653aa0f2c223019612320d8d3cf1f220aba082cd5306fa3122079c17b01ed02b607b93530801003612f9015020a06c4056800b03ca00340ba8197011e0224202842b1cba3f5c3fd87d30f9e36b4494400d801606c40f2829f141e0a641fe901504f609c40569465001a28cc6cf8641184603cc28a821b0c6241e4509421b87fe184c618815f07ae23e438081ae81e7002c0d881e5001a0a7c05683fd202a519413d8e611466367c611851507fa2c6c44b80f283cb15e42c486111ff1003680a827107fa09ec0d8800d2cde149c3af8a31042e3c42006c3fd1982151c310901504f639840d8800b001a18d432382bf0a2100361fe8cc101e64054758829f141e188413d8e61036202b400584911b320844105800d03ca10140a181d3076a2cc45f782fa836302b40d88b5f04360a7c12fc0ad1fb9086e082918b015a0ff480a82a5043651948f7421b941e) (q (ReplayFast.packedGroup 6 0xfe55f805c807b18ec0b9403b807a00fc01d45c38b86126c5a647dda48e4c448d7921b2f9e4a7a256c4bf235d12ae25684ab164112962618b5f2585002e00584a4837f002c0df418f8016063a323c00b0c8d1f4e00587d28677002c19d45a9801616a20c9c00b03251f1e0058a2e80bb002c02e42d580160b523d5c00b239d096e005825a8753002c1d447a580162af2221c00b08850fa600583e88d9f002c36746c180161b0239cc00b0e71189e00586268f43002c65f47798016403a3b6c00b17d1194600586508ebf002c7d54751801629ba39ec00b21c11cee00589008e63002c6e047298016298238ac00b11411c2e00587148deb002cc3845f1801617c2379c00b1a511bae00588348dcf002c3f846e580161fa2371c00b0e151b1600586e28b27002c2c944a986ea12a44a4463daeb232222ccd66f0ebe149a266c7a5064112968e788aa8897112cb47439f8e261cfa151c0d303fe3842109d05f215205fc7d140dd81ba084c2158ce284270a8c03b8b55042636246a887930466311c660875281bb354406e8d871b220e7c0fa8c46873f35446c8839f16aa084c6c4837510010e7e1098d8916aa3544252839f09623ab2252c2131b122d544008d50873f0c946a8800b06f234ec67181b9073658840c996a4854735441098d89001633042648ead29920c941ba82a3154a338c8e7814b15862f8a151cd51042633046c494c906ea3ab42648b550546311c06590dd19c60a84bf842a3864a06d4252940884ef1a6c2d6421396aa14546c78213188e354413b85172e763fa442788f3113a1f544258be3044a03746c381a92e460e7c2818d8102b247f42119493099a609c1f2807901b621a213bcd51042609dc28b8be2842714546c78d510a2e2f8cb9d81b71b222a2c54782130456166477541f5844a3b3c373837d08be534a06ec1f50a2a07d406e8d910f2e1c44362973b19c61cfc5a581c1054614a408740dd8d8a07d42818d8116aa1b9428a8d5117c6363c3c08159065a18f437a80dc8dcb1b145f182771aa11b1628b81f48c7b363c3c08be304522a2c5478d512e76604c2ccc84f10aa1f720facd5116aa362425887930b320dd40fa8d91154a0de44908d3b19c61c7439e96fb192602fcb52907e83eb16641ba8b551b1212c438888a91b1e24bc5f1892103e916665aa88011b1109de11587870e422a941d88853116e311c13b8d5f1b1109de390822b0f0e2a941d8884f11e622743ea885515162a3c2818d810a2a363c3b685988427140c6c041f584ee311a03fc07f152e0704310863b1cbe603c59f8ad903ea422468e94691652309c109863d166a0de45ac407f952e07043c887830f12355403f8d528d8714a400646a583820a0234cc51913e9101e12084068833188c20c421184222e1a085c10b105a20a43fc8251229e181c8c9467785fa572a09cc72d0271171e57884bb188d113607283c087e308bc2ae433990ea4a6a12ac25507e21fe42b98d0885ff0a7c3bc42778392145c6c48cc129920ddc5528ead19c634ec19c816084bf032c22641e7845e036412f83b0835f330428b81e7065a2f8c28b81e7065a06ba0f3cb570a2e2f94259876c82670dbc132800b0265058617f8a8d21ae058413b9179138a171c68a89b53116079a2e3ca8d02c2435c13b82d705fe45e44e28d152e465e842e381e70d861f820b0cd19151a058434c41e794f232520b0c2ff02c245e44e294b51a29058654681e7151a0c9411a813f02c6002c86b867702c207e233bca8d0a2e26d406986768d33145c4da42ff99020bfc6a84677938a08c405f952685ff435c546863b05fe1af433b82771a9a27141188d531a0e1ad48a689191a3119de54689c5046218ec86b89252bca346217fca8d138a435c61a86771a4e0e1c17f952d1a3119de8a68a8d138a341c6a986b50f1218ec33b8c35034e0c043838d5521ae0c94beb430181b20e9c35b88210602240a17fcd530016435c6a88789138a0c940c291cf186a201c64041858016061417f936683cf0c940f3412f827e04ba33bc223045e30d2338c5bf0b824762322c0cb090906fe04781be81e303c4319d715081e5902052d023092602947db46058b06099cb4045ffb07e1414a1945f7952e33022f6c5150efd178623091bc875744ac98c91ab261a169c1d545d98b4e1eaa2e4cd4f1a0e354c1a88bd08b8f349c69e83291a050fc639683f08b6734444cf4013a1b6281c00945ad871e27da2ced66f0cee149a2c3c5e52fb9161631886a48abb585432945538c5635ca1c5c37d0715150e0e092b68a8346f48388467231d14fe5d78857175114e6015810e8a5313ac024451185965b820cac0810dc9063e0c7819512f201ac41544a5827e06d2088c59702220fc2085c10b12d912862d785fe893f198c48e449389da4b0a247c607251d12368208ac120150d8e1b3836305e9122e292939088fb027c3a84457813e33ecb2f43358da60cd2226c49d19e510e63e3849686b7414424b848513c2622cbb64215842a49ba106ccc7292e33c2087caa30aba03245de83fd098611e463740c9a0d62a8c20f855d154611e413f925b01922b1493240c9a0d60a7c2ae906b1546184454b84c9016a114461185630aca11f40058077092a0a643208515041a043c375853909de1d244a480c8841b07b49298af1186a31242a18c06818b) (ReplayFast.packedGroup 6 0x142c66886b318b20e9406c863b09b655f43f285e30bba115407b80790516067440d881d113a0f74aa8951d0c0619a43f5428b81b20e940ac86b304524834afd951d1006227c451889d26b220741ef84d3055e029c3018359051511563df84550f75136e46d88d908ab22749e78454889704ec01a83a117520cac5d283fd064a5a3c45988af113a4f3c2258cd108ab5474906819d99ae067458a444b99ae2c54b378257033b60ac62c4035833a04ec26d8ba90a42335462c968f116a4d4c45793cf1166227458a8229089601e445d8cd70f1227e44fe80d90c76115448185310a96055c01a87d88a630ff4906951d0a0a3342290c513033913e67f58cd489b706741d0c52119aa04bc7f5419d8276335c58a8ccd074206745d443a18bca1e241d088e311f660ca1d0c7c50fb6182c0ff9466833b04ec666851719ae067466a412f8a2e04ba19fc4cb09b65544668425f8a26335c12f8ccd162a096c09d85170a7e2ea212fcb1519ae336c12f8aad1831097e66b8cd319b61c1458a825f0a62316212fccd719b62c542598cd50d7a2ea462c80d9129623843e1860b074108f658a8cd719a6333c90b888111b208f48f38cda847b2c546698cd7199e485c44088af0abe335444587c5036e097c60c419f8c5611b20b3c0db047904be097851b199904be09f82350de233541fe89db067e02842b08577116601dc44e819f301205440b38cb119a21afc27c8403025e00bc26492c2825f02842bb8077025d15de58a855b99aa335c48f80d918b1150e2a1825b02750c562f280810629150e58a85171752335c2898ccd0a7f23e462c44578a06334458a88990743144c666410d98b2306466a8b150976336cb3188b511ba4d4c06c894717be182c03b813b17520d14086433f8f161e1409d825b19b5053e2af88b111d21f7c457883d117612ec3c283a12aee55740d38f7b0e0e211406087330cc6053c1ef83e501ae115a12dc5150313122c28c81ab06ea062406e8b1719c252b4666418989161464413800b03560dd434d86d304b60c9419f83450a7e5a5c0c48b1f19aa190c65b41898f1e0622245c3950355112634d87950e8a17c42da41ab83561a6c0e0874c83571a6c3ca87d30e9100f63c8803c82b72f5c56b8b9912e225d45e2878f02b615820c4c325299206240d54443870e1ff212fc22304bd051e067814688470cb4211433b867e0cea20fc1c10549064e19b819287d304fc3d443e39426002a1cbc06930bd0c162048de485ff00c44dd409d872e1a7a019c03314c500d601a809c8493002c12442db895e513a16cc409127d067637883e28143067416c827d07fa145c2648cc1006e028216cc27d07fa145c660819d07fa145c2648ac685af18ac5ec41df874a0c0c18281de8193002c0648529016b070405a40c98a2e06fc84b848b0191078628181ce809301240f0800a83df2d7c2e180dc80930a7c1508a9709862a5c024800b04fe14a403b81ef135e00320f7c62101ba2c5c66e85771999012616c8a97009207b47468c1a80930b6474681ed152e07040248015100a60fc361404983de012427941ef952e0b5c0e084e303de405c00596af0a2e0bfa16cc2d709da044c0e0841f092613bc273800b0a2a04ec16c857b0b560b6c22495631bdd0b6620f81c109de13b4249800b0a2a04ec27382d908921b2c02542d985ae107c54b81c10016145408993912b8a217c30282d9198a082450983738532074217fc51509090b5e00585170a52107c0df8a97015607045d29097202e00349c887770b9a0c720dfc5150015065e064909682a7021483040c9827607044f0976d092e243447c8ba8816b0a84087408f8bca5e92044c51d0275002e0e080b5001609fc2948a9719821324961918b02a60a8414f862f0c621b0406481970112023cb3e813b0ab61fdc22485e9088606fa064c00b04fe02d431781c1152e330426481530c621b0415081d504e214a42ce81430191054e294827f05fd002e54b82a1001502ae0e0926e8017002c26485291982429a005c529016a0704087829f001602d4317829f0b5600542ed84c90a52330496190dd059e23543f887390b0617cc2e592e507d2100c05582d6816b2a5c2fb82a105320a7c264852903a2429c1508a97099214a446a8153152e132414f82991b2e14940e086f5016a150c6cf9603032e053497c80970b41054e2fb8a9709920a8486e829f0532070431085b10b321b1c05a8d9f0c82054c1b980cb0fd23d7c3c18c248d8f17dc14f8a9709920a8414c81d10a52429a2ccc5f7053e2a5c26482a10532074429490a7053e0a842d88611268607ac11a8209043e17dc0e08a970992149414c81d10a5218841388599125a2e94ac785072b7a00322d8c2a1152e132429488d487f714a42d8804a83a3365c29286c707f61b940e844499e0611246ba42ffa5860bfc0068f729023245c0fd952490134b0459f480784765f8410e4805802a0a023fece9f0e9e164a3f8d03d04fe4c521d5c7f107551fde042912c8ab7156c8d647f1a62a4c6436d926e810b0214887455b8ab645aa3f4caeb183230840f38bfe87bf0e9406c83de8ecb1fa43b2846520391fa63b2846327711d2e76394f3022101763a687570f2e1d2c387805d08a2003c54c94df277a06dc340905a880b306c66f8ccd080a2c5a02ec74d09d6537c0db86810a59))))) (q (q (q (ReplayFast.packedGroup 6 0x12147788377174d006e00d81c50f2e06dc28b85131426081c0248fdd1d4e3b5c03384e526e60a7402e857d09565f02033c7970f5e3a94279867b1afd0126509820b0a2e145400d81c50f2e06dc390802109d600bc01b91ab0f5e3a943a290dd0a1e12440dd97f7272a49bc7dd81e50fe61fe41a387ff11ae0bf44d1895908ba0c448f9401b838a06dc0e085292ac22a5c00d8e5b0e6e01243a1869b021e121421c8e8c8093558454b801b038a06dc39b827f0f2e07042b4820b041214a4024862f0c621b042798067198a2e9405a406780ce0f0c248873104ea5c4200dc01b053e06aa00dc631038a01243cb856904160a6414f801b048e1a9200dc01b059e621c24881cf0d490a662d59878838b1e5c187829912462a5c3cb8569041607143188a9709160e540e098790d4a0d9495f82fb05ea1d24133811328610a664918a970a521bbc0db8e5b28ca367c46a41df83a60e0a0e2c1ef015506d6005892281ef2d246b780f71a6206d461e871f1ae61c4401a83950e7d06d637d813a823b2a5c25e931681ef35bc07b8d73038a1c745a48c8b0c760364a96894b187a23649e782af05065e4a07bc1c50e3a4dcc3cb946d0fc21a3caad838f0c5e18c433f811d26da1d2437386a705a903ce07c863b2ba203641d280f301ee07ac0da87bb0f864f3c47082b10cae0d5418186d71a1d06d6ae8822901b203e43058161152e083c1ea40f3845218ec06c83a5034a343c0da86d70cae23843e180f3040906d6114835d0d6e1f0c07941a58c7603641d281df060103de0da8b8107fe2e9407c95d101b206840d383f52ef60a0c9f6881f0f862c6c07a406f97020ffc07c863b2ba203641d28325057e2f6c5dc897512e20a6435a8763034a19bc9a9881d0c4603d407b80c700dd0a6607c863b2ba20e945ed8bb90d6a0c02107c8252ba22e941ca81eb01f20e4ca968b8083d727ec51e8d2483ab03e4412863b2ba203641d28ba502c2225c0ea81b7046e083c15781eb050608a4117981f13f62f6c5dc82d70dfe1e0435a866e841f18ec06c881f279e1f0c46c860b17ee252c5fe41eb8372225c5d2838701f2209431d95d101b20c941578283037a07ac05f820f0c5227ea107c0bf0f8e1b5415c41d597020ffc44b8ba5070e03e4412863b2ba2036458d952d01ea1eec3e193cf11c20abc14181d5054a1884bd3839f13f50756ae8882501b203e444b83ff163603d43dd93cf0562095c5c0952d174a0e1c1928e5b05722014150902913f5074603b819d07fa2eea06fcfc72325023654b808d086e10c47ee408d886210dc04692c31dee12b2046c08d012a0744213843700ee09ec0ce81d50a3e083c32880df1b3a0cb43f68d59093a2d1a107c01f1d4e10e41c987a505e60b140eec33d01f107560e8843700ee09ec0ce808d012a109c270865104e2146433c83eb0121074654b83fd19d617820cdc4e503b902ae54b829f015607540cd81d10d86483a0eac1c10a750746005851503820a7c055801505f613b414c82a10336002cb9081d130da1aec46a40ab8336002c14f80c9009206ac29486310156003400a86472e4261b435d40ab8192002c3cb80ab061e425a0cdc19b0bda002a0cdc1c100160a7c0cd80c903aa0bec1cb81e10d49075615083fa83370a840e0829f0c42075410785d70b9e174c140831f07c60e5c104819b05f63a341908b30841f18bc107800b0f2e0a7c95f44ad805e4b0c15084ac8a7f0ac448192e087d33ae4b5d822901b75b1cafe959d2bb6036c359935b301a03d2050c0a107d10c1636d856a850b198418240a3aaba26b415a976680f3152c6c680790a2e2f9a03cc07902ea152c6c68515197501e603c8b5901ba35543c880a30a7d01e66aa8b5900f203743c883af109e2274479855b1b2615846c191fd08465544c138661050a21a22b0c54b0a0636322adc54b0a2a36322a5cb5901ba1abc192854b00ee13f464b454b81ba2d6448f80d9192d150e35082fa8a7f08ac1d9884f0faa249caaf45318b8e3112291c64f01b914868c99239115a4b3a27cccc31155136e5ff97a118ad129e11f85bf0b2e3b1c4b78ec10fe5128e06c82290b4908b6005984d045a115e66097c088ab08dca83444b99f218ac67a42d785ae2f7220ac6e306350a2606c80d505110446327841102210e868bf91950e5a464a1acc89516d90cfe0d38a76865740bc7e74323abd61f1a155d25f22e629b4675423d89c64bb20ddc6452ed9067692d812fa00204bc0ce41a389c60eaa0cec4e309da13ac13f8021075504be80084ed064504360b0810e81a30f1408d82ab1fb901be06c81a703461b3201acb1500de3064111803519ae032c068854302ce336a068c4f900df00d42388049162a335c253806f19b6034428a84c50c564c5a068c13b01a204bc5d4803508ae335a068cb1519ae00d4253812f17523354b4788b3113a034421e8471047a06ec19f853c80df2c540978ba9045200d466b81b719aa1e3c06884a308be01ba01accd7162a12cc01a810d0a3e335c58a8cd50de2316431d988b2bca336c92781aa821b335c666825b033a04bc291810c833b145458a8ccd175202042ad4035806a0674666428baa3a21bc20a419d8276335c58a8c5901b22f7c47c88e117521f0c0978c190446032c07a4035806a335c09d878913f22c541fe83a1175208a4195844b19aa) (ReplayFast.packedGroup 6 0x4ec202ecae30f0607c456b404995c62b842a38d34806b03940f182f4805300a401a4023845e0ecc42788f3113a1f540ac9493304e108caa8802300ae01f42ee83e10f964e22014c0290a260124033813a80930124044805d0052004c050807923b6145c5da40a18112012402e822f014203242f2862b0ab9032604480490142316c3c8894d3025028636980490112017411780290026028428b909719ce48a462d40a18092022402e802923b6145c1ba8049011200a400980c9045e0f545c9408981ba019c09d808917621c04024408f96de23f2044c5170051019e28a8028809300a428a80290a2e5db4568803502762c8402e81f31d6e2c5c2898029805201240478aea809300d402482270052019c02e80a1027624bc5688afd0c760222050c0290092019c02e84d9164a06ac1ba94c8811f00a40338049011e016c5928afd0c7600d411995e4811f04ec014808f15a2019c02e8049125e00d2047c06700522bf431d813b009200d411980899a42146c58b402980ce017402480350112023c09d892f00520e6406880bf1dba2e4c050851b18b503461cc854d027a219c79d934709f100a6033805d006a0124047813b125e02243c794ad1d5a0dd4192802901963b7426d935710222e4c3898077024250341b8851b09920a5c86e4029806a019c02e80491d5a52b4118802917fd023e044803500ce01240d583752959022601a804900ce0224a5a988b18cd022606880490462019c02e851b0112147431d813b1a42339c6a0408980ce01740248c6718b618ac047808881a3034401a806700ba3ab402440d18092019c3c7805d01a21d7431a86390c7631744f08b930abe22cc44e851918b6132428390ab0546317a068c0d1006a0124a56806681a30124118806701a2579463340d1809208c4033805d005102ee05d8123030d02ee2af88b10fbe08c40a78125135900a6b6788af279e22dc45d863b2f3a52ec3c78edd128e4fb4481847d069a0d3c1ef8029034a05ec36b8333106e57ea033cfff006a019c5d8804901a233f426c8c2101b651f442988b70175036e1ba866503721eb2068c0d100ce2ec40248793164208c400594c906ea155445788b511764f3c9a9885507660c94220816518c659943d880bf00ee153cb8c80db22ba503206dcb2118c60364aad8283055a095c40284cc81a3019c28e8bb081772c8411894e080cf0124033813b0f262c8463180d9215602d628c80dc80cf24bc024c06700922ebc28e80b480cf2c7c01a822f19ea1e4405d83b110a223740338cf912963182033c067064a002c224851b20a102ee0338375017606ac05a905081770dd4033832519ee02343d5851920a102d609d80672246146c58f8c6101b233d431d8165006a08bc033832500ba002c67085e5102e17bc7a7825700ee0dd408491dd2a0a062a033cc61016a2c7c67a8035075e214c3e1806700ba54bcb328283017e107c58f844b01960e6460f40b5963e33d401a83af10a223743c8805d2afa3182033ccf500ba2c7c0338c610c7600d411783af0302212c2ed93cf08ee240a033c067163e04ec67a81d119c216f401a406783a2062467a805d0016112c26492728093318458f8ce119ea017401a91db0276096c024405d89663ffc2558513162d012601a87910a3a036431d80490a2a330402e8ce72156112a02ec035198208a402e981719c20dd4af281ab00f1017625c860b279a5e9a024c63b006a096c1178bb52bca14545d7403f81b65aea01ccf931f6a117c7de401b8352121a009c5130a2e006c00986a70d3600e484b89e12eda125c06c81b707fe12540dd80f50f8623845ef813a8073004c3538039007e140c00a8517036e043cae18e5b053a0a844c8818300b900fe27580128073004c275801304fa070434a86a30036130c373869b0d4e145c0db827b068e09bc01c837501ce0a7414a827902e2046c3d080d1087a101201cc0130d36145c353826f036e0ffc0e087e104fa0c9400d84c30d461a5434187970eae017401f84790a5a5d0409d825f0bca5e22009c517003612543cb81b7002614a401c851500922a5c0cb80b4809314a43188a970c42176c3b58713006a02d4bb6849700920fc201cc013054206dc00d851700261e5c1ca8a97098661b42818067092a14a40e0810f072a1d2438992bf0ab2122c23883ff0c6218bc54b86210e420bec54484e7029a0bf4375876d04ce51940a886270bb600e406e89d70ca618ec46c88e3279e02ec1ef89031a6e48346248c43022e108c61a40bb81ba2d5c56c91df167d00e605d8038822f0ffc0a48b8917062df432981b307be238a05dcbc30176255c5b5918e81775a6c965403980722f0c8228d671f9d019e3cb801b00262a5c2618529072a61b41678503036e145c278848b039e1dfc240811709e60e5c35240138a2e006c3cb81b70fc2071425e85150a06004cbf5802f00ce00dc015941b01760c940dd9097255629ea05dc49507fe1d1437f874d06ea164401a813b1932203442987e310e607940d4853503b202ec22f8afd29422c820f2ccdf163a33b438d8bac80cf0ffc3a286ff0e9a0dd42c88ba5068e0e8c01a813b193210343c6885310aa0e9cb4c9279215221cc325845f0419004e28197eb28361e5c2c8874d0a2e06dc00981b70f2e1d14386870f0b2213cc033895505a10716af0801a8093)) (q (ReplayFast.packedGroup 6 0xdd409f802881af02ec6468cab295a2c3a06accab161e12ec1bb94c88177019c00e80d501762c2c60784b1295d02ee071801d0e0e035c25d81631396273c602837b0176598c5cc8029115e22c41a2883d0fbe23a4051c0a30d064fca0b1c70702c5035e071801d0e0e2bb416d40d5803a1c1c06a8b0b1606035c0b1c37905b50356033801d01aa32241bc84b110ae0c94099802881ab08c400e870700ce035416d837518b204fe1a1821881ab0de4400406780ce035200ec01d18fa01740338c79027e145c5cb8c7b0f122c04639832d247e31d48e0850b004631da09fcb0118f6017463f88c318e5007600e825b18fd007663d851518f22c040148343003a300c099c393043103560128cac812b025403383412fa90256353806780ce00946468cab097624bc5d1858d295a0c94194802918e204cc609813f01aa0252099c37506ee04cc63f406780520094587855703690096012806701af08cc5814067804a2c2c69a88bb10aa019c574802529222c0a033c025161a00a45858d351176215445888e90c561e141c98b030bbe2c040339821009208d409f9811071a058c05080cf1265019e5818325076500960128ca900ce0594014813f0682035406b4165804a2e846458ca900ce1634a5683251de220941bc888718f900960128165173e3224258892e82cb00a425d802502ca019c118839302d61c840a595f30c7a1a0c2d94165897608c431581b11d5a1b6c2d9402580ce04fc012814f01aa00a406bc1f903221cf204ac13f046a05944c69808804b32240a7813f046a08c40128c6d02ca602403b8095131a03740699555096e502a012c329004a146c06e40d581a626a403b891e80cf019c6088c0f097630144978b7d01aa301ca4e85e5065252b4c11802918020dd434181452db503566078c05097624bc28d8b7c80cf12c426c8c89003b12c43c281812a564d9406b80d5019654a4408823129c222c443e88b3113a18ac0d88a650b6611bc23680670eb618dc4cc885910c600743cf8865111a1ee434288c9088a021ca8e96bf1ed507462858c0a82572e8c4618b7c81f732542458078805710bc01540f397b62e3c5fe9151179903ae04482b500fa57cc1c3821080c3037431580788057433413e8015005e09fc03e829f09c603cc89c932f005641dc8578fa921d2168c0fb402b84e6005401490cd04fa19f427180f3227209fc0158fd522ea45248ad812b237100ae1398015005e00a4866827d0cfa01f414f84e301e644e4997827f266a16bc030846500564c4a030c24d0ff61edc3f980eb00c20f42075c5a301d607dc8e840eb82060ef402a81c323fe05fc0758f1c81e709cc13e90cd002a0224014807d070e138c14f827f005e4cd433e80f30b4e09443f987f90ffe235c0e89279209a43b40eb91332206441c1de8ed500aa1b4c0e1841d2b8a03ec89289bf05b9075e0bf88ef2645074613e90cd09c603cc13f802f03a2417c872821311dd074686681d108ca00ac89541d184fa433427180f304fe176c232802b07ee49bc56188ee81e709f400a90cd00fa0a7c014867d005e09cc13f80f322e63f4c83a914721fa45648db812b813e10ca079c27f1f9e167c13f90cd005e4cd413e8015005219f4079906720aa4194837893502fe090c30383bd0cc2040c369812b094258943e440f384fe4334017933504fa0054014867d04e643e42cf91b322ae090c04f916f02060ef449a817f0da604ac20e87c92f8e1e72037c0f300dd0716ba782cd171635aa09cc48d25865eec09c8b728377004c03c41b78bba10620d9c479023506a627e9050834b002c2648fdc82534b0c4f58d95025249720cbc3fd1eb1057613e815c82f74a54946845f216505b60bd807c82d305a40b687c71ac9062e59e8b0283130e1c014418184621d4a0bdd7fb014105de08d802b00a105c61c9802880a703a41f2817701fa014a05dc1a70f0612ec05d416b8976322c5cc8351066e31a20adc54702d63ab40ad8bd882bb005403e4155802613220a7c3410051050e2988f80827720242e4412589da0222091c4ef0141046627584ed00f9045e17a802881cf052c01440db8aea1df2068d2af2032266c96840c9a0ea433cb5996c681430bcc014408985ee00a203ec2fb0051019e207815480932b5c03e8ae700922b34044811915c62b8469a88bb10aa12bc0508ead1f12019c192835b0286057456a40a195c6022457084af00922b3408c8d41159d019e03e8ae700922b34044811915c62b8469a88b10fbe22bc452800b00ce2b7c0d5869b0b5a0dd456a85331d4502260098ae700fb019c56f8049159a07d456b4067805201745738049159a2b5ca48884d11d2212c9e788530fc6213c418837d07fe2b8c3c18acf0c76019c56a92f9070e24dcc3a828315a60ad415781fb03fe18ac26881d70e6a1a0c090875905f60c94186406780ba2b9c0248acd15ae524442688e906fa3964571405d8026002c4918028809300a4024842b15cd012602e8ae115c612bc56b804902961a8475683252be501760098ae70a2a0126571862b15ca1e0c0a5805d15c2012403384af274d01761c9814b15c618ac56b8783046e12242818a3f15be2b7456a86b306f2177c8bf911100ba2414081876911de23cc36f406795c618ac56b8ae10a8e012425782db1176267c1bc88550d062b54a4182c32ba2) (q (ReplayFast.packedGroup 6 0xda4427885310e21f0c20984170f625ad45bd80e315f10176022809703de017205ac01d002605840ea80bb00dd021e37084eb0a22021a036c05b0a2e01b2055c3ff163607ac5c083f50a1a03e2047c0dd24ce422472f8b3e80db016c04780ab08aa016c04780ab091208dc0e4806d098611c424a82fb0d06028400e827104fe116428a94651d621fe441d87f30ffe1e7c009816d05fa59bc0b48e170642551c3568b33017e010415096370d9e51440f4804f087a068405a849900ee03ec08e810900f233ac31597b0823b04745ec8d63168e0564114802c823b0cb45e5837917f504263c4863b2dd903ee19983310456031c3d8802d0f7a056443e8dab033e369a063cb7b06f22cea05ad2a32222098c3eb40ab80b6145472d80ab1cb6023c00e827104fe016c28a8eb1002605b4b3780ad0a4a56f405a80c1929202ee1eb815f186223e430940b59b8a3fd2056c2a50cce046a036c08f04e2016c758806d015a11540b640ad846e05a419087670ad101b604782fb00b614540098e5b00da02ae977809583aa043a036ce5b04e25194758816d2cde01b415295030c3a42f2036c0ab17de14940f7860d0c2201b2047c01d04e209fc02d84590a2a1fe441d8077053e0e1c1c98295053a3f7428196c3098612541ff83750026043c7aa811b011e0bf405a868305ce0c6c3bc831d02a2111c3568095015a1b740a487e7019600b4a53833e812b0ffc04a40b588f6004c04484f30ac6385c3d08536815b0ffc051832f015a086c59f40ad8c761e241d288f901b201e461a87c11a4d028e3c4832d03ce012204ac331059a0ec4429884b109a1f8c3e1883d11d21ec45bb8b7b1676028c57c408f83ba01be07c81eb07ea57443c1870703ce01ba043c08900cf243c3cc836d0ee501760228a990345016e02d804515323304264827f0345016e005827f00b60e542c282fb014204f40d2804104e20a5c72d8ea7309a06140b687290211016e02d81a500820a7402e80cd0d8a066202ec04109923304961800b309a080a02dc4c904fe151c00e81a5017e58dc034800d01ba01e431d86292bca2d4a029cedd185d00b61d280d901590096016837b004900b625d878f01b20e94b318025128e549445781a7018e03040298186804b18ec06c8a65128e3b742af8623005a22bc9e782b1055e01549fd9689010d008ea6b955c803b008c00e805b17310076011805d19022c0c64480250026323400e818b045212cc31e811d02ce320a02ec023160632240128013003a301402e8c8b096618f418a401d8052008c01280130c7a00740a5839b054244da00ec02300b62e6402e8c8b003a0c940118b03045232240128013191a1e0c2898503190232142f2808126f50076011805d19162c0c090805b173208a46448025002632343c185130a06320464285e501020e4425c889905164dec6348c8307a6278401192ef003a00940098c8d19122c0c31e871f180a0e4caf989f114ae0054995405d8a2a009202dc517004b016c011802500ba02ec1c38c58804b00a402d8067004a023c3c28023012a04845818b99032a1464640409580b6019c01283430a85023e02d8067004a00a41a286a12cf9019e011805d1919016e643802380b600a409580230682023cbeb8066811f04ac014805b01f6008c04a8b09011e02d44618c0c816b00a435580238256008c02d80b5173904ae0118029011e004c28b8049174608bc0958b7d046e052c37d8a3f003a2f24315837929a904ae01185170092004c04781c90255008e01181330026023c587805b027d04ce02d8029004606d4033402380b602d40998b09011e03ec91f8c91065a1e4446191c10046141464d4133811e04cc4618165011e04cc115802900b6058c91f8c1102960e4c22a862b242200720b1c05b02c6144c64a4163811e04cc01497a9109a23a40b1832d011e1e4460391c1004607420b2c13302d605940c08503011e48fc19680290f221bec60591c100450606047923f0a26323a0b5c08f118604ca0b2c02900b6304437d8ca08267016c586832d011e07cc42688e902ca2ba409986b10a262c120b2c029011e058e11b814b147e18ac2ef801c827f32b491f8513192d03ee05a8ca480cf019c65340b580ba019a02dc02901ae02d42ab800b01f609dc047805b096a04fc58784d915d104fe05a8233011e016c25a96cf117621542ab800b01f609dca5683af050e0adc09f8c01064e14745be413f81f60adc04780b50aae002c13b94b518e20c9c28e8ba281f702d402e80ba80b702d42ab800b0a321b4c0478b0500b6301ca5a854b01f61a6c2d686812959016e28c80b500b602ec28e8b9b011e2c1425d8ead064e00a419d8c6a81471c1c05140b5816a145458441338a062c1a071c62b044a0e2a05ac0b5011e230c28a8c0d0052035e1a18132816b096c28a8ca6811f023c02e8caa811f038c60781710052035c5cf80e3181e02d428a8ca9065a08dc585822f16661bec0a58c9f0a0628fc0f48705193a00740d0820106f2132c047802f0d064b1a05acca30e4202ec01280b518da0adc01440b5804a035c5cf87871616055c193949f0169038e1be8b0b01c61b2465140e3a922214c1be8b0b01c632a428f898901b9038e06b8b9f16161c0428980dc81af1c8428e80670a2e328a06acd47005102ee033801d0176323406a8c1301ae) (ReplayFast.packedGroup 6 0x2c526800b005a04dc002807d100a01ac04880cd008e08dc03f82c903721ed469f407f82da00641d44047801601fc002807d002a01ac04880cd017e00b43d5813708b21fec3e788050cea00ec0e4801d008e443c5e9824b1a7e06e43a782690d52164a048c00500fa2924005406b805a0014005813700fa201418c86a900d501fe06b800a80d70c5c375876d019a40b2025c0b7088638ba005c00b0051011e01680912ba2289407c80d90f1e0ed2005c097001603bc9a480052cf9002e0258005008e002c0098132808f01ac0258273012e03bc002807f008e0a5c04a851302620754c2684dc812b00149a4874d04761e6c04a83fd143e33ac9618091189d02560029349008e139c089802d2b8a149c2d080950b161dbc3b88501042e08b204ac85f2b8a08842e5873b12662abc1f78649013901fe02580ef000a0a9405b807f0bea17ec22180ac80ff01fc002804b012e03bc9a4806b2b8a02542d0407f81de001402582a5016e01ac139809700fe17d450f85fb16ca42f203fd349000a00b4ae285270b42139c0a683632876274c0b78a5880d706fc02580ef000a025c9a485a90ee206ac139801d005a01ac02382970a2a08ec03f858b01d604a203fc22110b901ae02585f90be603bc00282a5016e2d9408d404b805203bc04b80050096051401682a11c722a5c00582812b96095c00e851501a2058406e900124b601fc24a84b30936118c68682d92145012e077802d0502572c04b9349000a03f4025967d005a0a04ae5806b0a2a144c068816119d6496a035c74d017e00b414095cb02420074075806b038a03c45de80912ba228944088b8080d727b4a1d8c36809700b41408097000a0a940258141031d012e0778005054a02dc04b9349005a0a04ae580fd0b6e01ac009851501a203fc22183630ba2158c02540ff8026144c4a4406b81de001415280b7012e4d24016828104761c0c03585830b420a343a840fd805a00140138ceb01f903be01480ef012e0014163814501fe004c00a90d3026204ce15083728263004c00e80ad0a2a144c0608129878214b207fc0152cfa005400590d30e8e0074bf880eb01fe149c1fe8ff481ff002c37b86ed0e2a185429640ef812e03bc174802881df025c014801d000a03bc0a280050052434c08980670aa200b4140824f0ff6218413280fe81fb4a8c01680fd201903fe009802d0a26140c0608991201a4a8c48580fd93ce2cdc93f40ef801600a4869801d01de5fc407540ef8aa2093c3fd8861005a4034951890b250903461fe8013003a009c0c181d50175025e002807d002a00a404b84590ff61edc03e802d100a572c06880f119d5034603e802d100a572c06840eb805a034a068d11901a2496a058d2c3005a40fc1e18128812f001403e8675005a201418c8097073a146c35386a92b5216ec30a800b0161025e04b801c81a730c40af84fd185d02c62648456812f001403e802d100a0c6413382c3002a19d435086a70d52164c058804d012e0a4402e40b1800a01f435486a70d4200b44028319062e0b141618675017e034c02e80b10ec213c411d875f0a26140c06081ef032e36ca069c07d09ca00b44028267001e034c2ff8ed901d6144c06084c303de009c6d940eb898a58aa069c02d0dce034c28980c10c3d034e01695a90476071434f870b038e087430f80d30566057ca928c2e812f1a5c15280c100161bd43bd856313bd0016002808785ca00a2002c00505ce00a202ec3190dd5001614e8004800f036407a87890981001600282df005100160038ef70009001e0028a97150200b401d82510ff61edc014800507fa08fc02e8435084a4b0c04397e50cfa03ac23280ef309232cc95980071fed0176540802d0076094400283fd012e3f74210805d150209443fa87a30ff61edc3f9879f24be498485092552e92117c1dc84a7050a5aea075d05908a642ea02ec7f911ae1fec3db805d2236114c958409787fa00b48008f9b203a407c80d846506ae4b0c2109010810f1d949dc406d872a03aa002c29f000a33ac14f800501ba4b4c7ee862b03761322002c02d000a290c7ee84c308f228ea002c06d005a00ec54082510ff220ec3fd87cf0fe6202c014810f0d3a046c1af8fdd080605fc0d6867d098655fc625800501fe03f423c8223019613549798289211901b688c806d25a600b401d8a8104a21fe441d87fb0f9e1fcc40580291fba1254087817f0cfa55fc0d68c4b000a03fc07e822301961354144908a80db00b480c405d9e8e44e404284008087447496b895323c500b6014802d028a00b4276808d04f600b4098810f04fe00b413d805d0a2a010c0a583ff092a0074a8c8069031a004c13880b51fe64aac2bf82e50d5a03046e2812a808700b413d805d0a2a5464034827f008601dc0068ceb033a016c249405d80ba13b4016405d811a09fc016951909923304034800d19d6124a02dc1af02c2025c4d8402d84f6023402d851700b601b4022801304fe3ac4a3296a104e2007404395b1153216542bc857b05f657ccad796e106ea0e1c1ff82fd2cde1bac356876f0eea017424a84c306c211440958077078e04bc27196fd005904ae1d280dd00f2499c31d862b211219bc3838d26805b093c3fa87a30ff220ec1ff807701c603ec0a487e7019600b40a980fd02f2258207dc63b0bca21245fb40e38662)))) (q (q (ReplayFast.packedGroup 6 0xa7499a8393072a0b9c2ec824f0ff61edc12b8375056a0ffc021812f0046006402385130115011e015802d1e55008e002812f005600b414095cb003a4cd42ec824f0ff61edc12b82b500ce008c21482148047037403c80470286008c0474067805600b41fe84c90d25010e0128387000a00ac16f802d05020b9c02180670032083a033c01d07260e541c382df06ea001415a8067004214640374067842201e421f8be1099e050a021c025003a0e4c1ca8387000a00ac16f802d05020b9c1ba83fd0086013400cc0670f3200642ea404d912e01ba021c387004a0b7c1c9839505ce0dd4002802b003a0b4c03786d307fa00b414095cb0bb2093c3fc88d70086004400c8faf04d9010e1fe8005005600b416e865b0d16132455d4025803a0e4c1ca8387000a00ac16f802d05020b941ba82b5047e099c021804d02ea3e7c1ce821f0a36037403c814300b2297c6a78025167d023e31d853e8117037403c863b24ce14fc40c93cf107e212c1d98d272aba30d202cc079008e45440a1404d8726010c002802b05be00741728395070e0b9c2ec824f0ff220ec3f98375009a016428980dd00f20ffc015802d0502095c010862b011d016600283a50056176415a802d047e022c06e8079008e050c02c863b22a249e493b8a5f036e354a045c4e3005610a401080b880b3084403c80470286133c840404d800a00ac17e801d056a1b4c1b685190992050c336804722a25e6c198926e808f03740168d3909fa2cd2021c00505be0b9c1728043005a0e740ba83fd00560a0413382fd0bb2093c3fc883b0a123d4401084c9262a1a4c51c833280870014271800500560b7c016801d05ca0a7499a82e7008600dc795800507fa0dd41738395072600ac01b8ed907fe0bf42ec824f0fea1e8c3fc883b078e011c0a48021009a016436d87e7019643aa02cc3fd0132038a026c02d0f99011e002837505be0b941738395072600ac1ff82fd070e176412787f50f461fe441d83c7056a18ec0108047227201342f29134809b20ec46b83310ada18ac7d24047808e028cb5380fa808f0ffc079817f01c5010e1fe802b005a0a04369836d0d321324823923b1575002e3538948800b00a4005804703820b8413e82e304de0d04192801d000a0ad402681c9005a00ec45c87f9108e235c3fd87cf0fe61ffc54083a50a9a33ac02c80d10086244412a872d0cbe197431d97dd070a01e43c48513074e215414d4059805a00ec80691112546401c8e9928b0dfa04b420080d904521524afd404d808e002c13e833705c20b8c0e083fd039200b401d88b90ff2211c002804d2f76022c1a4838302721154b02404d8992115452e4047808e002c170827d05c60cdc1378343000a140c02682971a15013628980130016070401682e100760b8c45c87f911ae1fec3e787f30ffe0cdc540801d000a0ad4026841f00b201e452e82c9051a34fc027809701a21cb40214059816e00b400582e1009a070401d82e30b6e2a040028a5d05960b241468367051e34fc04a80a7015a282c379809d0ace0162056c72d04aa161c7aa40a78a5e472204ac5030a26009cbdd83f30e1211fc04e40478016011c14b834107fe070401682e1007609f417188b90ff2211c46b87fb0f9e1fcc3ff833704de2a04192801d074a001415a8095015a0d2405380d100861cb412a8911070218ec92897510cbe19743e8404399d600b401d911d25ae010c1fc91e326ee02f4afd84a32ca5029e675802d007622e43fc88d70fe61ffc4058a81201a4444951840b2516480480391d308021bf48d080d92bf6029c2d240ad99d602fc00581c1005a0b8401d82e311721fe446b87f31502007400282b52b6a02b406880d70cb63b2a06bc68d12221c845768fcd0e5653a461840d199d600b401d88b90ff61f3c3f987ff22724b6496d901f23ca4ddcbdf95fb023e128cbdb40ada546102c945920123a6196494140958016011c14b81c1005a0b8401d827d05c622e43f9888d066e0d041a1800507fa149c27a809505960b2432080ad09920ff4016800d1b2a2a4c06894f528ba330481d40d1ac0a4b0a056d1c9152613ca04ac00b05c60b84045c00514b9011e0058337000a107c05b8283068208ec1ff827d04de0d0c192801d008e02442828981012a0a4c2c4808a812b33ac016800b05c201340e0803b05c622e43fc884711ae1fec3e787f30ffe1e7c2db8a81064a007400282b506920b242218d3f0b72013c02c8a010876183c24a8097012a02b487f9059223a446c7d88fd92f6e1cb401e826a815b33ac124847107c25ec485d872d03bd0256675802d007644e496c901f23ca049c9bb933b012a5bca04bcceb005a403488892a32162401c94591d3080218240e58095894657ea045c00b068208ec19b8005083e0074192834307fe0a0c02380910a0a2604b9a82930c361604368869f01161be2048c13b01ba28aca97829b16ae01245258b28808f0014005841f068208ec0e0802d05c200ec13e82e311721fe446b834307fa149c023865b0b120b2c31f84ff2392282c4888026808f002c1a1834107fa149c19b8005083e02dc01682e1009a08ec17181c104fa16dc137801d008e007c16497350c361d343cd80bb013a009a023c3fd05ba110c14683ed1a7e131c02c800c801700a4005814b008d01aeae88a2509fa03e2023c00500fa) (q (ReplayFast.packedGroup 6 0x41c1024003801e008c014800305d600b4002900d00e21fcc177829708b6113400f40238052000c175802d000a403403887f305de00440008fef203e123c7f08297001f00b4012800580060014007844d04fa258c1ed400f84fa09bc0028029006258343f9800305de00440e08467076e00c42d18001047e3d5484e908521de103c2e086631d823f62002c27d0052000c17782eb002207040008005052e00d41e084e7245a14b2002c02d03820044002800900020c2c014800305d600c4b0687f30ffe0bbc2d18325047e09bc7aa905b0e9a4b54247872d0cc61d2c34386250bba47843f782612ca654bc53e400987fa12940d983c4800b09f4014800305de00040028011258600c4b0687f50f461fcc411880b05d607041378297001224f2002c27d0052000c1758011258600c4b0687f50f460bbc0e084651b4245dc08840038022000c002827d001e33ac22d802d206600661fe84c308f203c2007c00500061184016903c800b00b4008901900070044001800f04fa00141ed8ceb07fa376c319400f84fa000c0028461262900164b1800384fa00640078011000200a417c8005052e000491b92a32412000c27292cc801f00740028297002200a4016803b2c1a1fcc40588230fea1e8c00c826f00124b0c1a1800105f21a9c71a868300461fe442387fb0f6e1e7c2d181c1064a009c01b91e1246a481cb0f83d92ca60d2c0be800e806f000401683fd01e2129423c84e52459009e00892c3017e0704192802d0a5a009c1f4927f015e1d02013c3fd004e11e42524009800257a4943856f0ae2474c8e582970012471a011c0112231006614e8005800a00b47e0800508ce09f44b190ea800b0064008802d1f363ec40008fef0202001480681d327010066011832503820044014800500020be4341827d003200140088001250a48d47d98e748047004486040198b460004888910920b2446c2a280231cc64414889845f222a11e46ee4005803209f400880048033006401680258022070434e401980520a540e0826f05da00b4008803b2c1a00944b1811b00020c2c96a80190b82478200cc7f30cc6481c4b48019259613ec9574025838200447ee4023885a11842329058803f000401690391fe2123c7f140179bea107a008c029002200041dd4011853a00a400882ed00560704175802d266a22e43f985d904de00047cb802d209e00dc411802d266a198c7d18fb9020259ac1a4802d1fb6409c1dc805f0b8a070c48486011e4e3f9a008c02905da00ac0e082eb005a4cd445c87f30bb209bc000801121d6005c3ff802b089e46241dc80570046268c00f866305760a540e19224804700ac8fb401f805617143038295243d004601b802905da00ac0e082eb005a4cd445c87f30ffe1e7c2ec826f06820d0c00f97b50022008c012910323d604041dc8a1d05fe5aea012c03706ea0f1cafd8261250e0c241c38393072a0ffc01281011a5611a443d888129f657f49794025806e449412284090255008e3fa87a30fe61ffc0e08325000244348e6923d2bf609841dc8a1d148a5aecafa822901c2152417f401183820004008909e803f00a4176826f004647ec01482ed00560704175802d266a22e43fa87a3006e09bc01187b32bd2007c89c81010fe61e7c2ec8341064a015414a839307fe009497a9291244500968688409007d008e0e0826f0052007c01b82ed00560bac016933511721fcc3318023003247a2011c6630b820a5400c8037242625a411e401f806e00047629189250e437484c8429111d00661dc84a6802300a417681c105d600b499a88b90fea1e8c3f988230ffe1764ad58010802f00ac995401180520bb4175826f038243cc83190871d2a59ac4a98261023e0f64b2986d9045218ec06c8353052a4242002c1c11ea900060148005005e0002007d2510c760f540b983808003000400c841f05060b840e0800500560b8c2ec833706820d0c192801d09c65fc459983ff001e0d24164828d0022007c1e783cb1a7e00840ed8023009e005c281802500f203741ea8914803f0014271828d05920d24141802b0bb2093c3fc8847009616e40ed803900420f44214801e80732cccbf884e3005a4cd401585d9049e1fe4423801d074a0f3401080170a06007c26184710046009403c80dd24da18ec0498a4504a64b7c30c92f2804b00ac2ec824f0ff2211c0128039206a305c2f2805080730204021803907020d645bd404386fe2be444a8af480734bc4871872d22710096951840902f5008e016900d283a2674b758038803f4a6c19c8e8d0705005e1ff801d005a0244264903d1f5a02040ad4011806e0012007c0051666138c19b841f016e0d04333853d0022003c00b801f01660b742bd80230a2614144de880680470f440024011800a138c19b841f016e199c29e8b3303820d047179503002204542bc929307a210a42898617288e201a00cc00509da0004295800480030a7c172802d053a0e4c1ca8387000a00ac16f828105ce176412787fb0f9e0094ae5801902ea010c11c8023025e443c02380010c11010e4d48f9f0b061a22011c51b02ea0074172802d266a0b9c002802b0bb20b7c1ba82b50046016419a816080470b7c01681752b6a0014015828105ce572c01584c9005a411c55d88ef20a6029200cc387004a001401582df005a0a04ae5801d05ca) (ReplayFast.packedGroup 6 0x1cb400c40038002000c01191bd004a00e400d84110a45000e014800305c60bb4275800e800700b400091bd0002009c014917f029e008c19b832509da1d340188079003a02ec15282831c6a13c401482f9016e000c1b380db0076507462a8afb187e48fc629403180021cb48df4027800200a477f8023066e09bc16f82eb237a00a41ca8495004e009401c8031007700048174027892a009c0128031007300047e74031800200e401891bf0002458c8a1898b0cc6020a013c00101ba4cd403c9267004a00c401c80271f9d00e600090708063000487c4027800203743258623229a46fc00097c70e46466c8a191630ce60ee412086632666040424184070fd60d7404d94c2804b00048dd402384de00a40118025005e00c401e82e305de00ec0138039006900f600091bd04de00bc01b8039800212fa01bc00128a2464c7e2913d23224b0c1d085c101be57a4465829711a63c4c8a74031800200c48de4035800246f2018c4210052009401780230a26053c018800105c602fcb3c84c50d4e45fca99829706d630c40af80530039009e017829709ca009a018c001005e0b040008421092a00bca2883fd04de00ec01880351f9e000401482f9056a125405f97c7098a11c400e80372336170446482d9241a21b43cf80d90f72231c34895e70bd6137c3df40378002399c89f403580023f4487d91452386467493697c713324b8c3d3886b10b25b542b9879f079258c422d80a88063000401482f9005e1084a2883fd066e09bc7e2913d230e464433897c704820a5c8a786071d4e131423887eb0cb6204c4f44025805a13ac014802300620b8400093351dfe10a48bf802109c60092018c429083600a401190bf05f1008e14e802904de0b7c17582ed004600b6000854080470a54000842908364cd477f80210045009e0009451227a457c8a7935d232246342e0834b0215009600090dd21ee074c03d402380022a6c8b090dd228243dc8d791551bae465a00dc0012355006632791b0802f42e460b85e520690046000917e801302fc03c84a906fa2cfc6838d4d02ae006a002c0dd15e200f461a400380020e940248003206a305c3978fed0c9a18eca9793ed17ba2ee440e87270d6a0f72001c049170a54bc5c64001800600240008123053a0012004c035000b000c0028001053e004408b4005801200b4002869c801313ac001800102490016002800900060046000829f02450026002800300020a7c08b40058012000c0008025000a005408b829d0031001600280030002005c01880290012514412887f31046000c0168281004a00140088001004e0bc427380370046118c01c8421217a37d43ee4039800201ca011c0010cee008a01bd45104a21fcc4118003005a0a040009239259e19dc15e4027801200dc0088ceb0002000c92f923925ae127c96d4025806e00240088031000600040138273002a2a0412887f30ffe33ac0124027800a000c0008027002f0a7400b402780123d540028011001200c4a2882510fe600e401380430d0600fc3fa87a30f3e4bcc12c8aa71bb24a74afe4043800a0044004803128a209443f98039004e00dc341803f0fea1e8c3fd87b70f3e00b487890cf0192096455395ed1d7257f436e8ce4804f00c400092d7218a4acc02b96bb018613a4013403f80060024a288011000a0484ba48e6324d100e6018800928a209443fa87a3006e004401c8ceb25ae4b6c31692b280730024001802d00220aaa01bc0090022000c0008037002a045c14e8039003300647ee4039801200440169270806f0ff40018001005a0a040398a0a806b000c000829d022d009e91c8bb3259d009692f9239256625748f14023a13e0af4873401f82aa018200cc1b31d91005e27781168023000c0008011022e13bc0024011802200a41ca800505e20024018960d0fe61e7c14e801d002e095c13980610032119c232845f25860eb42108f552bfa4aba00cc061001200c4b0687f50f46000c00c842119d6431c85090c30c5a42ea00ccda11b465f9c18290dc802f000c0308a1f003100461fe8029072a0e1c1c98005001200c4b0687f31046000c000829d0022005c139801f098613240a2853902ee11e4273851501560bf4011846723120af49654023806258343f988230ffe000455889a32195007e14e801980123f7200bc0091ea900461fe8003000200b42ed8409081e0a0403992ae801313b4002c003005a00040448805002a0024002801719d60f1c01683fd2d46103c0088a0a802f000c00080890012001400a8963227500461e18a75264d001600180010012001491c911d1e1e497a004c00919d6002423083c7000600b40008089002a028420783db002e00640084017853a3132008c3fd000600040448015005a2014550817f0161002600285a300060004050829d0616446408081ad021d0016001800109d60222001c005005a000c0e0904c800b09f4002800919d5003e0e080170235002600280030382103c9954005838200440168003203a00c4000923904fa09bca2892d723c609443f987f510161e7c3ff88230f4657ec1308309060e4a1c9618005017e0a7414b9289241658ec1a582a9054e4af4235852110f6220423a95fd09f64aca002d2c325ae5144016901d00623c840009239218a00247ec83bf2ca618ec3c4865501da03a433788e10cd6))) (q (ReplayFast.packedGroup 6 0x1e43c183ff1292041485c800b159230ac02b86b50e4a134a005c4ef00cd001e00d800100be039c002800d02c2000c27780670012004c4a480108003017c00680090006006c050815d00fa0ad43418001008e010c01f910f0b36001c0e484892086203c01e40078006443c00280090026003403c801d00520ffc4a48105002e0154003837d039a2cfc2518d06800f30d49568c2880030004001805f000a006c0ae828101420ad40068009002600a40b08055000e08dc038806f00b9001e4a4803504210006002800900260034001827f04e2017c000818d30ae0e5c005801f02c2014c7f9963909ce039c4a492a3005e001c4f1866109ed002e002800d0006021c00f831b02c1000602f8271000a00a400680030036002c020963700d2007c007805b0001003e150800d0012004c002816105fa130c03084710076483401b400b800a0354086807d014201240058010801b00340158015001e003400a802b00060a04004800503c1005600680030232000c014801d001200341388515000a5a840328063078e01dc0ce86b909d60114a328eb10056004c1ba818902e20134027841509c61dd40628015092207bc1d5401587fe0f1c0ce802b092a159410e81c7002a009c01c8661004a19cc36d88cc802b004c07d80f70f2242240f3862b16f50036004801d0052000c002805f001a006c0098503006600540ae811701ce0044060804903aa007a006c05f001200740148003000a09fc00d8019072e016400684950022004c07384ef016a019c0604019800a00a413f8003003201640349637021d0066001801b014200140148eb100be0024009801d005a012400c82a100a20304008402d83aa05b200cc003003601f43418271000a00a413f8eb100ee017c0048013003a140c01680bf2c6e01a4006804b092a159436a81a11cb611540b6858f0d5a0044035811d003235bc1bc8d4480d70e9431d81090aa61e4406396650f764f3c1aa93ed069e1c9c6a4401b853e006a02fc515001100ce14081cf01e100a628b8009800a0022001c1c104fa000a002c08d00be001400a807500522a5c00e806b00ce039c039803280d700a400285fd0a36007c00e851300d501d6002829d00562a5c016405f800a0054014800500562a5c02f84351fb900a613e80058a322a5c00280288017002c014405d80ba00a2036c06d0051016e02d8028800300042564073afe200a2038c147005101be4c7802880cf434c014405fab5e00a202cc0011451015e239802880ab1c64014405386de00a2028cb330051013e375802880970004b454049858600a2023c00122cd010e0009170807f00048b2403d800245b201dc001228d00e600091be806f00048cf4031800243ea017c00122f9009e00091b2800f00048c24005811a146c0028003004e00c4003814b0502028401b802f019e033402e83e68063000c002851b004e001c1408429028e00c4016403794920bea018c01d026a0334050805d00d6115403f4007800e0a5c08c802c800f1a5c01880068067004428980d28063000408c82c0800f1a5cb2480bf050204641ff8257003a00c41f38193000e097400840078002001c8bd4031817e0ffc24a80330326001c01880358bce4032019c0f92ba22e04a9681ea800f0f5c618800702bd00c61ff804901b203d43dd93cf12060ac43aa814917b22f2c1bb94a6804f000c00fc00122dd00160468005000611240018005053a0e5400f8013003a146c013401f800245cc83382150852007a013c49703525db2002c519000a0a74275802c800b00a41c9800509da006e14e802c800b0a5414e8029070e0dd428d851300021e6c00180891dfe0a0401496c5000a006c5208319058e164c30a8001000a469a011c0011fa21b6c7ea401f88ce459a00dc001003a0a04ae595b507ce125403790012296419c887916d22d2459c121809f020600ca00ccdb517f635c444a8da8801f000419540098992330400d40058852008400d400384f600a400782ef000a0d0c00181ed005e007c01483430006003c177800503da00bc004826f00025b344f881ed0992130c11b832300ea11e4b4e400f800200a41a18003001200143a6800f003227ac06e807924da46ac32791bc80330004014834300060014004874d001e0cdc71a80270dd2052c17c81ed13e22844261838908fe0c4a004c02900320bbc00480050686000c0f6802f003f00d4000801b08c2463a00cc001237a00a41a18003001200141378019029600040f684bf006d0066014834300060014007c02f166500260148343000600242148421000a09bc01482ef2d9a27c403a81ed05c6051c066819a801309bc00280290686000c19b84210852002407289f12d9a01d414b87c7037a2972004c00108521502002c02906860e4c001c0290046000c00c8005001e0b8c01a8001005e27ac06e829700520024005942500c1003e0008029005e27ac8de80dd00125fac007400980023f0c9514005800200640148003005e008c0a78337064a00c4171800522fe1ba43538001005e007405d81fd25ee5a72002c001092a00a400e80050012007c8c14009852e02fc1ff800b284a4be40048a84806300040018023029e0064014802f0e9a009c8bf86e9052e007405d81bd0e2e4be454982c109e5009e000801f2379006614e8002801f000406e807924da) (q (ReplayFast.packedGroup 2 0x13ac002800d00be0dd4000802b003a00a4001806d0012001c011817f010a00c2004c005001a017c0b0802902e20ffc0c4837500020024009801d000609c4a32804510861ab4010812a800f03745ab8d53035e135a000c01d000a003406e863b0012004c1d280290006017c000801b000e00fc073812101ba) (ReplayFast.packedGroup 0 0x40018119000213b4001801f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37480 : (runProg 6 (evenMask 217) (s37480,get4 s37480 0) p37480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6217 := (m.poolC false [17, 45] [30] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6657 := (m.poolC false [40, 45] [30] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h46 h82 h84 h86 h88 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u102 := (R u38 Z1924 38)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R (R Z6825 u46 46) u110 110),(R u1 Z3 1)⟩,⟨(R u15 Z737 15),(R Z4384 u26 26),Z7434,(R u15 Z737 15)⟩,⟨Z1821,(R Z5089 u87 87),Z1821,Z1821⟩,⟨Z2700,Z6031,Z2700,Z2700⟩⟩,⟨⟨Z159,Z3680,Z6925,Z159⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4560,Z7690,(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2010,(R (R Z5454 u87 87) u96 96),Z2010,Z2010⟩,⟨Z2961,(R (R (R Z6220 u46 46) u82 82) u110 110),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z3874,(R (R Z7064 u46 46) u110 110),(R u1 Z414 1)⟩,⟨Z1349,(R (R Z4801 u72 72) u87 87),Z7802,Z1349⟩,⟨Z2241,(R Z5587 u96 96),Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z6522,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z582,Z4104,(R Z7245 u82 82),Z582⟩,⟨(R (R Z1522 u22 22) u26 26),Z4908,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2530 113),(R Z5776 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R (R Z6696 u46 46) u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,Z6848,(R u65 Z29 65)⟩,⟨(R u15 Z759 15),Z4424,(R (R Z7484 u46 46) u110 110),(R u15 Z759 15)⟩,⟨(R u108 Z1849 108),(R (R Z5112 u26 26) u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2753,(R (R Z6085 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3722,Z6972,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4648,(R (R Z7719 u46 46) u110 110),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2037,(R Z5501 u87 87),Z2037,Z2037⟩,⟨(R u106 Z3007 106),Z6283,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z459,(R Z3931 u96 96),(R (R Z7141 u46 46) u110 110),Z459⟩,⟨Z1392,(R (R (R Z4823 u26 26) u72 72) u120 120),(R (R Z7837 u46 46) u110 110),Z1392⟩,⟨(R u108 Z2286 108),Z5648,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3177,Z6561,Z3177,Z3177⟩⟩,⟨⟨Z618,(R Z4146 u96 96),(R Z7264 u82 82),Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4964 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z5854 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,Z6867,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4470 u96 96),Z7612,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1879 38),Z5149,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2824 63),Z6134,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z249,Z3769,(R (R Z6997 u46 46) u110 110),Z249⟩,⟨Z1261,Z4720,Z7748,Z1261⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5522 u26 26),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3045 127),Z6410,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z499,(R (R Z4006 u72 72) u96 96),(R Z7181 u82 82),Z499⟩,⟨(R u84 Z1434 84),(R (R Z4851 u72 72) u96 96),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2345 u110 110),Z5683,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3216,Z6594,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4316 u26 26) u87 87),(R Z7290 u82 82),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4988 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z5927,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,(R Z6749 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z113,Z3639,Z6898,Z113⟩,⟨(R Z940 u20 20),(R Z4516 u96 96),Z7651,(R Z940 u20 20)⟩,⟨(R u38 Z1936 38),(R (R Z5427 u26 26) u87 87),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2920 49),(R Z6182 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,Z7020,(R u15 Z320 15)⟩,⟨Z1317,(R Z4747 u72 72),Z7773,Z1317⟩,⟨Z2135,(R Z5547 u26 26),Z2135,Z2135⟩,⟨Z3093,Z6458,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z539 79),(R Z4062 u87 87),(R Z7220 u82 82),(R u79 Z539 79)⟩,⟨Z1480,(R Z4881 u72 72),Z1480,Z1480⟩,⟨(R Z2479 u44 44),(R Z5739 u96 96),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3244 63),Z6646,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z711,(R Z4354 u87 87),(R (R Z7358 u46 46) u110 110),Z711⟩,⟨Z1788,Z5017,Z1788,Z1788⟩,⟨Z2655,Z5991,Z2655,Z2655⟩,⟨Z3454,Z6783,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,Z6830,(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R Z4404 u26 26),Z7450,(R u79 Z743 79)⟩,⟨Z1828,(R Z5094 u87 87),Z1828,Z1828⟩,⟨(R u49 Z2717 49),Z6042,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3686,Z6935,(R u84 Z175 84)⟩,⟨(R Z1046 u22 22),Z4576,Z7695,(R Z1046 u22 22)⟩,⟨Z2019,(R (R (R Z5461 u87 87) u96 96) u120 120),Z2019,Z2019⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6230 u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z424 1),Z3879,Z7097,(R u1 Z424 1)⟩,⟨Z1356,(R (R Z4809 u72 72) u87 87),(R (R Z7814 u46 46) u110 110),Z1356⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5600 u96 96),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3139 63),Z6536,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4112 u120 120),(R Z7249 u82 82),(R Z590 u44 44)⟩,⟨Z1532,Z4916,Z1532,Z1532⟩,⟨(R u113 Z2534 113),(R Z5783 u120 120),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R (R Z6700 u46 46) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3559,Z6853,(R u65 Z34 65)⟩,⟨(R u15 Z763 15),Z4432,Z7579,(R u15 Z763 15)⟩,⟨(R u108 Z1855 108),Z5117,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u38 Z2765 38),Z6090,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3739,(R (R Z6978 u46 46) u110 110),(R u1 Z213 1)⟩,⟨Z1142,(R Z4684 u120 120),Z7733,Z1142⟩,⟨(R u38 Z2041 38),(R (R Z5506 u87 87) u120 120),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u106 Z3011 106),Z6311,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R Z3974 u72 72),Z7150,(R (R Z482 u26 26) u42 42)⟩,⟨Z1401,(R Z4828 u72 72),Z7842,Z1401⟩,⟨Z2295,(R Z5655 u96 96),Z2295,Z2295⟩,⟨Z3188,Z6570,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z622 15),Z4160,(R Z7272 u82 82),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4968 u26 26) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R Z5861 u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3325,Z6730,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z6872,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4492,(R (R Z7619 u46 46) u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,Z5155,Z1912,Z1912⟩,⟨(R (R Z2855 u87 87) u120 120),Z6143,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R u38 Z260 38),Z3794,Z7002,(R u38 Z260 38)⟩,⟨Z1267,(R Z4728 u120 120),Z7753,Z1267⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5530 u26 26),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3057 127),Z6422,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4026 u72 72),(R Z7187 u82 82),(R u106 Z503 106)⟩,⟨Z1447,(R (R Z4857 u72 72) u96 96),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5707,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u110 110),(R (R Z6614 u46 46) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z671,(R Z4324 u87 87),Z7298,Z671⟩,⟨(R Z1736 u42 42),Z4997,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2622 113),Z5954,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R Z6756 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R Z6907 u82 82),(R u65 Z118 65)⟩,⟨(R u84 Z953 84),(R Z4534 u96 96),Z7658,(R u84 Z953 84)⟩,⟨(R (R u38 Z1945 38) u46 46),(R (R Z5432 u87 87) u96 96),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨(R u49 Z2929 49),(R Z6195 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z354,Z3847,Z7026,Z354⟩,⟨Z1324,(R (R Z4753 u72 72) u87 87),Z7780,Z1324⟩,⟨(R u106 Z2172 106),(R (R Z5563 u26 26) u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z3097 u44 44),(R (R Z6478 u46 46) u110 110),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4070,(R Z7229 u82 82),(R u79 Z550 79)⟩,⟨Z1492,(R (R Z4891 u72 72) u120 120),Z1492,Z1492⟩,⟨(R Z2504 u110 110),(R (R Z5747 u96 96) u120 120),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3250 127),(R (R Z6659 u46 46) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z720 u110 110),(R Z4362 u87 87),(R (R Z7366 u46 46) u110 110),(R Z720 u110 110)⟩,⟨Z1797,Z5030,Z1797,Z1797⟩,⟨(R Z2670 u20 20),Z6002,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3462,Z6790,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,Z6839,(R u65 Z21 65)⟩,⟨(R u79 Z748 79),(R (R Z4412 u26 26) u120 120),Z7455,(R u79 Z748 79)⟩,⟨Z1837,(R Z5100 u87 87),Z1837,Z1837⟩,⟨(R u113 Z2732 113),Z6062,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z182,Z3701,Z6944,Z182⟩,⟨(R u86 Z1059 86),(R Z4580 u120 120),(R (R Z7701 u46 46) u110 110),(R u86 Z1059 86)⟩,⟨Z2028,(R Z5469 u87 87),Z2028,Z2028⟩,⟨Z2992,Z6255,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R (R Z7124 u46 46) u110 110),(R u65 Z437 65)⟩,⟨Z1369,(R (R Z4813 u26 26) u72 72),Z7821,Z1369⟩,⟨(R u108 Z2276 108),(R Z5607 u96 96),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3153 127),Z6543,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4130 u87 87),(R Z7254 u82 82),(R u108 Z600 108)⟩,⟨Z1536,Z4920,Z1536,Z1536⟩,⟨(R u113 Z2538 113),(R Z5787 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z6712,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,Z6857,(R u1 Z38 1)⟩,⟨(R u15 Z767 15),Z4452,Z7588,(R u15 Z767 15)⟩,⟨(R u108 Z1859 108),(R Z5135 u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u86 Z2797 86),(R Z6103 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3759,Z6982,(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),Z4696,Z7738,(R Z1154 u24 24)⟩,⟨(R u38 Z2045 38),(R (R Z5510 u26 26) u96 96),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3023 63),Z6326,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z486,(R (R Z3990 u72 72) u87 87),(R (R Z7159 u46 46) u110 110),Z486⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4836 u72 72),Z7852,(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2316 u46 46),(R Z5661 u96 96),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3199,Z6578,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z633 15),Z4176,(R Z7277 u82 82),(R u15 Z633 15)⟩,⟨(R Z1630 u24 24),(R (R Z4976 u26 26) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2572 113),(R Z5869 u120 120),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3341,Z6738,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,Z6881,(R u1 Z89 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4500,Z7634,(R (R Z887 u20 20) u22 22)⟩,⟨(R Z1922 u102 102),(R Z5190 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2881 u24 24),(R (R Z6156 u46 46) u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3800,Z7008,(R (R Z295 u72 72) u102 102)⟩,⟨Z1277,(R (R Z4737 u26 26) u72 72),(R (R Z7763 u46 46) u110 110),Z1277⟩,⟨Z2099,(R (R Z5536 u26 26) u96 96),Z2099,Z2099⟩,⟨Z3068,Z6438,Z3068,Z3068⟩⟩,⟨⟨Z512,(R Z4036 u72 72),(R Z7193 u82 82),Z512⟩,⟨Z1457,(R Z4863 u72 72),Z1457,Z1457⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5714 u96 96) u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),Z6623,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z683,(R (R Z4328 u87 87) u96 96),Z7342,Z683⟩,⟨(R Z1761 u102 102),(R Z5002 u96 96),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2633 113),(R Z5962 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3420,(R Z6761 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3654,(R (R (R Z6913 u46 46) u82 82) u110 110),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z4542 u96 96) u120 120),Z7670,(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1977,(R Z5442 u87 87),Z1977,Z1977⟩,⟨(R u113 Z2943 113),(R Z6202 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z375,Z3858,Z7034,Z375⟩,⟨Z1333,(R Z4758 u72 72),(R (R Z7791 u46 46) u110 110),Z1333⟩,⟨(R u106 Z2182 106),(R (R Z5578 u26 26) u120 120),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3109 108),Z6490,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4077 u96 96),(R Z7235 u82 82),(R u79 Z557 79)⟩,⟨Z1497,(R Z4896 u72 72),Z1497,Z1497⟩,⟨(R u49 Z2515 49),(R (R Z5751 u96 96) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),Z6666,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4370 u26 26),(R (R Z7373 u46 46) u110 110),(R u15 Z726 15)⟩,⟨Z1810,(R Z5044 u120 120),Z1810,Z1810⟩,⟨Z2681,(R (R Z6014 u46 46) u110 110),Z2681,Z2681⟩,⟨Z3467,Z6810,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,(R (R Z6844 u46 46) u110 110),(R u65 Z25 65)⟩,⟨(R u79 Z752 79),(R Z4416 u26 26),Z7471,(R u79 Z752 79)⟩,⟨Z1845,(R (R Z5104 u26 26) u96 96),Z1845,Z1845⟩,⟨(R u113 Z2743 113),Z6070,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,Z3716,Z6962,Z194⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4632,Z7711,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u38 Z2032 38),(R Z5487 u87 87),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u106 Z3001 106),Z6272,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3894 u72 72),(R (R Z7133 u46 46) u110 110),(R u65 Z449 65)⟩,⟨Z1382,(R (R Z4818 u26 26) u72 72),(R (R Z7829 u46 46) u110 110),Z1382⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5616,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨(R u127 Z3164 127),(R (R Z6555 u46 46) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4138,(R Z7259 u82 82),(R u108 Z607 108)⟩,⟨(R u86 Z1546 86),(R (R Z4955 u87 87) u96 96),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2543 49),(R Z5832 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3296 127),Z6719,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,Z6862,(R u1 Z42 1)⟩,⟨(R u79 Z791 79),(R Z4460 u120 120),Z7595,(R u79 Z791 79)⟩,⟨(R u108 Z1864 108),(R Z5144 u96 96),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u63 Z2814 63),Z6122,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3763,Z6991,(R u65 Z238 65)⟩,⟨Z1248,Z4708,(R (R Z7744 u46 46) u110 110),Z1248⟩,⟨Z2049,(R (R Z5518 u26 26) u120 120),Z2049,Z2049⟩,⟨(R u63 Z3031 63),Z6338,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u106 Z495 106),(R Z3998 u72 72),(R (R Z7169 u46 46) u110 110),(R u106 Z495 106)⟩,⟨Z1423,(R (R Z4846 u72 72) u120 120),Z1423,Z1423⟩,⟨Z2341,Z5668,Z2341,Z2341⟩,⟨(R Z3203 u46 46),(R (R Z6587 u46 46) u110 110),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u79 Z647 79),Z4184,(R Z7282 u82 82),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4980 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2594,Z5903,Z2594,Z2594⟩,⟨Z3359,(R (R Z6744 u46 46) u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,Z6891,(R u1 Z101 1)⟩,⟨Z934,Z4508,Z7645,Z934⟩,⟨(R u38 Z1928 38),(R (R (R Z5420 u26 26) u87 87) u96 96),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R Z2885 u24 24),Z6164,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),Z3826,Z7014,(R u15 Z308 15)⟩,⟨Z1285,(R Z4741 u72 72),Z7767,Z1285⟩,⟨(R Z2108 u42 42),(R (R Z5540 u26 26) u96 96),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3082,Z6450,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),(R Z4044 u72 72),(R Z7200 u82 82),(R u15 Z519 15)⟩,⟨Z1467,(R Z4867 u72 72),Z1467,Z1467⟩,⟨(R (R Z2475 u44 44) u46 46),(R (R Z5729 u96 96) u120 120),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨(R u63 Z3237 63),(R (R Z6639 u46 46) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4346 u87 87),Z7353,(R Z695 u46 46)⟩,⟨Z1783,(R (R Z5009 u96 96) u120 120),Z1783,Z1783⟩,⟨Z2645,Z5978,Z2645,Z2645⟩,⟨Z3437,Z6773,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z146,Z3670,Z6919,Z146⟩,⟨(R u84 Z1006 84),(R Z4548 u96 96),(R (R Z7683 u46 46) u110 110),(R u84 Z1006 84)⟩,⟨Z2004,(R Z5450 u87 87),Z2004,Z2004⟩,⟨(R u113 Z2953 113),(R Z6211 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3863,(R (R (R Z7049 u46 46) u82 82) u110 110),(R Z379 u24 24)⟩,⟨(R Z1339 u82 82),(R Z4766 u72 72),Z7795,(R Z1339 u82 82)⟩,⟨(R Z2214 u44 44),(R Z5583 u26 26),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3116 108),Z6510,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z568,Z4084,(R Z7240 u82 82),Z568⟩,⟨Z1504,(R (R Z4902 u72 72) u120 120),Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z5764,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R (R Z6691 u46 46) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4377 u26 26) u96 96),(R (R Z7393 u46 46) u110 110),(R u15 Z731 15)⟩,⟨Z1815,(R Z5054 u120 120),Z1815,Z1815⟩,⟨(R u84 Z2688 84),Z6019,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3493,Z6818,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z6826,(R u1 Z4 1)⟩,⟨(R u15 Z739 15),(R Z4392 u26 26),Z7444,(R u15 Z739 15)⟩,⟨Z1822,(R Z5090 u87 87),Z1822,Z1822⟩,⟨(R u49 Z2705 49),(R Z6034 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3682,Z6926,(R Z162 u20 20)⟩,⟨Z1023,Z4568,Z7691,Z1023⟩,⟨Z2013,(R (R Z5456 u87 87) u96 96),Z2013,Z2013⟩,⟨Z2965,(R Z6222 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z3875,Z7066,(R u1 Z415 1)⟩,⟨Z1350,(R (R (R Z4802 u72 72) u87 87) u96 96),(R (R Z7804 u46 46) u110 110),Z1350⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5588,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3126 63),Z6527,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4106,(R Z7246 u82 82),(R Z587 u44 44)⟩,⟨(R (R Z1525 u22 22) u26 26),Z4909,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2531 113),Z5778,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R (R Z6697 u46 46) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,Z6849,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R Z4426 u96 96),(R (R Z7485 u46 46) u110 110),(R u15 Z760 15)⟩,⟨Z1851,(R Z5113 u26 26),Z1851,Z1851⟩,⟨Z2755,(R (R Z6086 u46 46) u110 110),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z206 1),Z3724,Z6973,(R u1 Z206 1)⟩,⟨(R u86 Z1122 86),Z4676,(R (R Z7727 u46 46) u110 110),(R u86 Z1122 86)⟩,⟨Z2038,(R (R Z5503 u87 87) u120 120),Z2038,Z2038⟩,⟨(R u106 Z3008 106),Z6288,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z460,(R Z3963 u120 120),Z7142,Z460⟩,⟨Z1393,(R (R Z4824 u26 26) u72 72),(R (R Z7838 u46 46) u110 110),Z1393⟩,⟨(R u108 Z2287 108),(R Z5650 u120 120),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3182,Z6562,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z619 15),(R Z4148 u96 96),(R Z7265 u82 82),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4965 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z5855,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,(R (R Z6727 u46 46) u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,Z6868,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4474,(R (R Z7614 u46 46) u110 110),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1880 38),Z5151,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2826 63),Z6135,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3773,Z6998,(R u38 Z251 38)⟩,⟨Z1262,(R Z4722 u120 120),(R (R Z7750 u46 46) u110 110),Z1262⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R Z5526 u26 26),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3049 127),Z6414,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4008 u72 72) u96 96),(R (R (R Z7184 u46 46) u82 82) u110 110),(R u106 Z500 106)⟩,⟨(R u84 Z1435 84),(R (R Z4853 u72 72) u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2347,Z5704,Z2347,Z2347⟩,⟨Z3221,Z6596,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z659 79),(R Z4318 u87 87),(R Z7291 u82 82),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4990,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2609 49),Z5931,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3397,(R Z6753 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,Z6899,(R u65 Z115 65)⟩,⟨(R Z941 u20 20),(R Z4522 u96 96),Z7653,(R Z941 u20 20)⟩,⟨(R u38 Z1937 38),(R (R (R Z5428 u26 26) u87 87) u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2921 49),(R Z6186 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3832,Z7021,(R u79 Z341 79)⟩,⟨Z1318,(R (R Z4748 u72 72) u120 120),Z7776,Z1318⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R Z5548 u26 26) u120 120),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z3094 u44 44),Z6460,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4064 u87 87),(R (R (R Z7223 u46 46) u82 82) u110 110),(R u79 Z543 79)⟩,⟨Z1482,(R Z4882 u72 72),Z1482,Z1482⟩,⟨(R u108 Z2497 108),(R (R Z5740 u96 96) u120 120),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨(R u63 Z3247 63),Z6650,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z714,(R Z4356 u87 87),Z7360,Z714⟩,⟨Z1789,(R Z5018 u120 120),Z1789,Z1789⟩,⟨Z2658,Z5994,Z2658,Z2658⟩,⟨Z3456,Z6785,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,Z6832,(R u1 Z18 1)⟩,⟨(R u79 Z744 79),(R Z4406 u26 26),Z7451,(R u79 Z744 79)⟩,⟨Z1830,(R Z5096 u87 87),Z1830,Z1830⟩,⟨(R u49 Z2719 49),Z6050,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z176,Z3688,Z6936,Z176⟩,⟨(R Z1048 u22 22),(R Z4577 u120 120),Z7696,(R Z1048 u22 22)⟩,⟨Z2024,(R (R Z5462 u87 87) u96 96),Z2024,Z2024⟩,⟨(R (R Z2989 u26 26) u42 42),Z6244,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z426 1),Z3880,(R (R Z7103 u46 46) u110 110),(R u1 Z426 1)⟩,⟨Z1361,(R (R (R Z4810 u72 72) u87 87) u120 120),Z7817,Z1361⟩,⟨(R u108 Z2273 108),(R Z5604 u96 96),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3140 63),Z6538,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4114,(R Z7250 u82 82),(R Z591 u44 44)⟩,⟨Z1533,Z4917,Z1533,Z1533⟩,⟨(R u113 Z2535 113),Z5784,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),Z6702,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z35,Z3560,Z6854,Z35⟩,⟨(R u15 Z764 15),Z4440,(R (R Z7584 u46 46) u110 110),(R u15 Z764 15)⟩,⟨Z1856,Z5125,Z1856,Z1856⟩,⟨(R u38 Z2767 38),Z6094,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3741,Z6979,(R u65 Z221 65)⟩,⟨Z1148,Z4686,Z7734,Z1148⟩,⟨(R u38 Z2042 38),(R (R Z5507 u87 87) u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z3013,Z6314,Z3013,Z3013⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z3976 u72 72),(R (R Z7154 u46 46) u110 110),(R (R Z483 u26 26) u42 42)⟩,⟨Z1404,(R Z4830 u72 72),(R (R Z7849 u46 46) u110 110),Z1404⟩,⟨Z2312,(R Z5658 u96 96),Z2312,Z2312⟩,⟨Z3190,Z6572,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z630 15),Z4168,(R (R (R Z7274 u46 46) u82 82) u110 110),(R u15 Z630 15)⟩,⟨(R Z1627 u24 24),(R Z4969 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2568 113),Z5862,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3326,(R Z6731 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R (R Z6878 u46 46) u110 110),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4494,(R (R Z7627 u46 46) u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),Z5156,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2860,Z6146,Z2860,Z2860⟩⟩,⟨⟨(R u38 Z262 38),Z3795,(R (R Z7005 u46 46) u110 110),(R u38 Z262 38)⟩,⟨Z1268,Z4732,(R (R Z7755 u46 46) u110 110),Z1268⟩,⟨Z2083,(R Z5531 u26 26),Z2083,Z2083⟩,⟨(R u127 Z3061 127),Z6426,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4028 u72 72),(R Z7190 u82 82),(R u106 Z504 106)⟩,⟨Z1452,(R (R Z4858 u72 72) u96 96),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5709 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u110 110),(R (R Z6615 u46 46) u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨Z676,(R (R Z4325 u87 87) u96 96),Z7322,Z676⟩,⟨(R u106 Z1752 106),(R Z4999 u120 120),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2623 113),Z5957,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3413,(R Z6757 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R Z6909 u82 82),(R u65 Z126 65)⟩,⟨Z963,(R Z4536 u96 96),Z7660,Z963⟩,⟨(R u38 Z1947 38),(R Z5433 u87 87),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u49 Z2930 49),(R Z6198 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z360,Z3848,(R (R Z7031 u46 46) u110 110),Z360⟩,⟨Z1326,(R (R Z4754 u26 26) u72 72),Z7781,Z1326⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5564 u26 26),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3099,Z6482,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z551 79),Z4072,(R Z7231 u82 82),(R u79 Z551 79)⟩,⟨Z1494,(R Z4892 u72 72),Z1494,Z1494⟩,⟨(R u49 Z2509 49),(R Z5748 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),(R (R Z6660 u46 46) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4364 u87 87),Z7368,(R Z721 u110 110)⟩,⟨Z1798,(R Z5033 u120 120),Z1798,Z1798⟩,⟨(R Z2671 u20 20),Z6006,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3463,Z6791,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,Z6840,(R u65 Z22 65)⟩,⟨(R u79 Z749 79),(R Z4413 u26 26),(R (R Z7457 u46 46) u110 110),(R u79 Z749 79)⟩,⟨(R Z1840 u44 44),(R Z5101 u87 87),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2733 113),Z6063,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3703,Z6959,(R u84 Z183 84)⟩,⟨(R Z1075 u87 87),Z4584,Z7702,(R Z1075 u87 87)⟩,⟨Z2029,(R (R Z5470 u87 87) u120 120),Z2029,Z2029⟩,⟨Z2995,Z6256,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z440 65),Z3884,Z7128,(R u65 Z440 65)⟩,⟨Z1370,(R (R Z4814 u26 26) u72 72),Z7822,Z1370⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5613,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨(R u127 Z3154 127),Z6546,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z602,(R Z4132 u87 87),(R Z7255 u82 82),Z602⟩,⟨(R u86 Z1543 86),(R (R Z4952 u26 26) u87 87),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2540 113),Z5788,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3274 63),Z6713,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3577,(R (R Z6859 u46 46) u110 110),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),Z4454,Z7590,(R u15 Z768 15)⟩,⟨Z1860,Z5136,Z1860,Z1860⟩,⟨(R (R Z2800 u102 102) u120 120),Z6107,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3760,Z6983,(R u65 Z232 65)⟩,⟨Z1155,(R Z4698 u120 120),Z7739,Z1155⟩,⟨(R u38 Z2046 38),(R Z5511 u26 26),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u63 Z3024 63),(R (R Z6334 u46 46) u110 110),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z488,(R (R Z3992 u72 72) u87 87),Z7161,Z488⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4838 u72 72) u96 96),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2318 u46 46),(R Z5662 u96 96),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3200 u46 46),Z6579,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4178 u120 120),(R (R (R Z7279 u46 46) u82 82) u110 110),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R Z4977 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2573 113),(R Z5870 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3345,Z6739,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,Z6882,(R u1 Z90 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4502 u120 120),(R (R Z7639 u46 46) u110 110),(R (R Z888 u20 20) u26 26)⟩,⟨Z1923,(R Z5191 u120 120),Z1923,Z1923⟩,⟨(R Z2882 u24 24),Z6158,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z300,Z3813,Z7009,Z300⟩,⟨Z1280,(R Z4738 u72 72),(R (R Z7764 u46 46) u110 110),Z1280⟩,⟨(R Z2104 u42 42),(R (R Z5537 u26 26) u96 96),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3071,Z6442,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4038 u72 72) u120 120),(R Z7194 u82 82),(R u15 Z513 15)⟩,⟨Z1464,(R Z4864 u72 72),Z1464,Z1464⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5715 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),Z6626,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R Z4330 u87 87),Z7343,Z688⟩,⟨Z1765,(R Z5004 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z5963 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3432,(R Z6762 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R Z6914 u82 82),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4543 u96 96) u120 120),Z7671,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1978,(R (R Z5443 u87 87) u96 96),Z1978,Z1978⟩,⟨(R u113 Z2946 113),(R Z6206 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3860,Z7036,(R Z376 u24 24)⟩,⟨(R Z1335 u82 82),(R Z4760 u72 72),(R (R Z7792 u46 46) u110 110),(R Z1335 u82 82)⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5579 u26 26),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u108 Z3111 108),Z6494,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z562,(R Z4078 u96 96),(R Z7236 u82 82),Z562⟩,⟨Z1499,(R (R Z4898 u72 72) u120 120),Z1499,Z1499⟩,⟨(R u49 Z2518 49),(R Z5752 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),Z6668,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4372 u26 26),(R (R Z7379 u46 46) u110 110),(R u15 Z727 15)⟩,⟨Z1812,Z5047,Z1812,Z1812⟩,⟨(R u84 Z2682 84),(R (R Z6015 u46 46) u110 110),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3488,Z6811,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,Z6845,(R u65 Z26 65)⟩,⟨(R u79 Z754 79),(R Z4418 u26 26),Z7472,(R u79 Z754 79)⟩,⟨(R u108 Z1846 108),(R Z5105 u26 26),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2744 113),Z6074,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3718,Z6964,(R u1 Z195 1)⟩,⟨(R u86 Z1112 86),Z4634,(R (R Z7714 u46 46) u110 110),(R u86 Z1112 86)⟩,⟨(R u38 Z2033 38),(R Z5495 u87 87),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u106 Z3003 106),(R (R Z6278 u46 46) u110 110),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3895 u72 72),Z7134,(R u65 Z450 65)⟩,⟨Z1388,(R (R Z4820 u26 26) u72 72),Z7830,Z1388⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5629 u120 120),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R u127 Z3165 127),(R (R Z6556 u46 46) u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4140,(R (R (R Z7261 u46 46) u82 82) u110 110),(R u108 Z609 108)⟩,⟨(R Z1549 u96 96),(R Z4956 u87 87),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2544 49),Z5833,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6721,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,Z6863,(R u1 Z43 1)⟩,⟨(R (R Z810 u72 72) u96 96),Z4462,(R (R Z7601 u46 46) u110 110),(R (R Z810 u72 72) u96 96)⟩,⟨Z1867,(R (R Z5145 u96 96) u120 120),Z1867,Z1867⟩,⟨(R u63 Z2815 63),Z6126,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3764,Z6992,(R u65 Z239 65)⟩,⟨Z1251,(R Z4710 u120 120),Z7745,Z1251⟩,⟨Z2050,(R Z5519 u26 26),Z2050,Z2050⟩,⟨(R u63 Z3035 63),Z6346,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z496,(R Z4000 u72 72),Z7170,Z496⟩,⟨Z1424,(R Z4847 u72 72),Z1424,Z1424⟩,⟨(R Z2342 u110 110),(R Z5669 u120 120),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3208,(R (R Z6588 u46 46) u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z648 79),Z4186,(R (R (R Z7287 u46 46) u82 82) u110 110),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4981,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2595 49),Z5915,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3392,Z6745,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3633,Z6893,(R u1 Z102 1)⟩,⟨Z935,Z4512,(R (R Z7648 u46 46) u110 110),Z935⟩,⟨(R u38 Z1930 38),(R (R Z5421 u26 26) u87 87),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2912,Z6166,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3828,Z7015,(R u15 Z309 15)⟩,⟨Z1286,(R Z4743 u72 72),Z7768,Z1286⟩,⟨(R u106 Z2110 106),(R (R Z5541 u26 26) u96 96),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3086,Z6451,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z524 15),(R Z4046 u72 72),(R Z7201 u82 82),(R u15 Z524 15)⟩,⟨Z1470,(R Z4877 u72 72),Z1470,Z1470⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z5730 u96 96),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R u63 Z3238 63),(R (R Z6640 u46 46) u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z702,(R Z4348 u87 87),Z7354,Z702⟩,⟨Z1785,(R Z5010 u96 96),Z1785,Z1785⟩,⟨Z2647,Z5982,Z2647,Z2647⟩,⟨Z3439,(R (R Z6775 u46 46) u110 110),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z150,Z3671,Z6920,Z150⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4550 u96 96),(R (R Z7684 u46 46) u110 110),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2006,(R (R Z5451 u87 87) u120 120),Z2006,Z2006⟩,⟨(R u113 Z2955 113),(R (R (R Z6217 u46 46) u82 82) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z3864,(R Z7050 u82 82),Z406⟩,⟨(R Z1340 u82 82),(R Z4767 u72 72),(R (R Z7799 u46 46) u110 110),(R Z1340 u82 82)⟩,⟨(R u108 Z2217 108),(R (R Z5584 u26 26) u120 120),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3117 108),(R (R Z6517 u46 46) u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z573,Z4092,(R Z7241 u82 82),Z573⟩,⟨Z1510,(R Z4903 u72 72),Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R Z5765 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R (R Z6692 u46 46) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4378 u26 26) u96 96),(R (R Z7394 u46 46) u110 110),(R u15 Z732 15)⟩,⟨Z1817,(R Z5055 u120 120),Z1817,Z1817⟩,⟨(R u84 Z2689 84),Z6022,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3495,Z6819,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z6827,(R u1 Z5 1)⟩,⟨(R u15 Z741 15),(R Z4398 u26 26),Z7446,(R u15 Z741 15)⟩,⟨Z1824,(R (R Z5091 u87 87) u96 96),Z1824,Z1824⟩,⟨(R u49 Z2706 49),(R Z6035 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3683,(R (R Z6928 u46 46) u110 110),(R Z164 u20 20)⟩,⟨Z1037,Z4572,(R (R Z7693 u46 46) u110 110),Z1037⟩,⟨Z2015,(R (R Z5458 u87 87) u96 96),Z2015,Z2015⟩,⟨Z2966,(R Z6223 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z420 1),Z3876,Z7072,(R u1 Z420 1)⟩,⟨Z1351,(R (R Z4803 u72 72) u87 87),(R (R Z7812 u46 46) u110 110),Z1351⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5596,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u63 Z3127 63),Z6534,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4108,(R Z7247 u82 82),(R Z588 u44 44)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z4910 u96 96),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2532 113),Z5779,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),(R (R Z6698 u46 46) u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3555,Z6850,(R u65 Z31 65)⟩,⟨(R u15 Z761 15),(R Z4428 u96 96),Z7487,(R u15 Z761 15)⟩,⟨(R u108 Z1852 108),(R Z5114 u26 26),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u38 Z2756 38),(R (R Z6087 u46 46) u110 110),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3733,Z6974,(R u1 Z207 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4680,(R (R Z7728 u46 46) u110 110),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2039,(R Z5504 u87 87),Z2039,Z2039⟩,⟨Z3009,Z6292,Z3009,Z3009⟩⟩,⟨⟨Z470,Z3966,Z7143,Z470⟩,⟨Z1394,(R (R Z4825 u26 26) u72 72),(R (R Z7839 u46 46) u110 110),Z1394⟩,⟨(R u108 Z2288 108),Z5652,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3184,Z6563,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z620 15),Z4150,(R (R (R Z7268 u46 46) u82 82) u110 110),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4966 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z5857 u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,Z6728,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3596,(R (R Z6870 u46 46) u110 110),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4476,Z7615,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,Z5153,Z1897,Z1897⟩,⟨(R u127 Z2846 127),Z6138,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z256 38),Z3774,Z6999,(R u38 Z256 38)⟩,⟨Z1264,(R Z4724 u120 120),Z7751,Z1264⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z5528 u26 26),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3051 127),Z6416,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4012 u72 72),(R Z7185 u82 82),(R u106 Z501 106)⟩,⟨(R u84 Z1440 84),(R (R Z4855 u72 72) u96 96),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,(R Z5705 u120 120),Z2401,Z2401⟩,⟨(R Z3224 u110 110),Z6598,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4320 u87 87),(R Z7292 u82 82),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4991 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z5938 u46 46) u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z6754 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R Z6902 u82 82),(R u65 Z116 65)⟩,⟨(R u84 Z951 84),(R Z4524 u96 96),(R (R Z7656 u46 46) u110 110),(R u84 Z951 84)⟩,⟨(R u38 Z1940 38),(R (R Z5429 u26 26) u87 87),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2926 49),(R Z6190 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R (R Z7023 u46 46) u110 110),(R u79 Z344 79)⟩,⟨Z1320,(R Z4749 u72 72),(R (R Z7778 u46 46) u110 110),Z1320⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5549 u26 26),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R Z3095 u44 44),Z6466,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4066 u26 26),(R Z7227 u82 82),(R u79 Z544 79)⟩,⟨Z1490,(R Z4889 u72 72),Z1490,Z1490⟩,⟨(R u108 Z2498 108),(R Z5742 u96 96),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨(R u127 Z3248 127),(R (R Z6657 u46 46) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z718,(R (R Z4358 u87 87) u120 120),Z7361,Z718⟩,⟨Z1791,Z5019,Z1791,Z1791⟩,⟨Z2664,Z5996,Z2664,Z2664⟩,⟨Z3458,Z6786,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R (R Z6835 u46 46) u110 110),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),(R Z4408 u26 26),Z7452,(R u79 Z745 79)⟩,⟨Z1831,(R Z5098 u87 87),Z1831,Z1831⟩,⟨(R u113 Z2727 113),Z6054,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3697,Z6937,(R u84 Z177 84)⟩,⟨(R u86 Z1057 86),(R Z4578 u120 120),Z7697,(R u86 Z1057 86)⟩,⟨Z2025,(R (R Z5463 u87 87) u96 96),Z2025,Z2025⟩,⟨(R (R Z2990 u26 26) u42 42),Z6248,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z429,Z3881,Z7105,Z429⟩,⟨Z1364,(R (R Z4811 u72 72) u87 87),(R (R Z7819 u46 46) u110 110),Z1364⟩,⟨(R u108 Z2274 108),(R (R Z5605 u96 96) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3151 127),Z6539,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z593,Z4116,(R Z7251 u82 82),Z593⟩,⟨(R u86 Z1534 86),(R Z4918 u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2536 113),Z5785,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),Z6706,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3561,Z6855,(R u1 Z36 1)⟩,⟨(R u15 Z765 15),Z4446,Z7585,(R u15 Z765 15)⟩,⟨Z1857,Z5128,Z1857,Z1857⟩,⟨(R Z2775 u22 22),Z6098,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3756,Z6980,(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),Z4688,Z7735,(R Z1150 u24 24)⟩,⟨(R u38 Z2043 38),(R Z5508 u87 87),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3018,Z6316,Z3018,Z3018⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z3978 u72 72),Z7155,(R (R Z484 u26 26) u42 42)⟩,⟨Z1413,(R Z4834 u72 72),(R (R Z7850 u46 46) u110 110),Z1413⟩,⟨Z2313,(R Z5659 u96 96),Z2313,Z2313⟩,⟨Z3195,Z6574,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z631 15),Z4172,(R Z7275 u82 82),(R u15 Z631 15)⟩,⟨(R Z1628 u24 24),(R Z4974 u26 26),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2569 113),(R Z5863 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3328,Z6733,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3615,(R (R Z6879 u46 46) u110 110),(R Z87 u82 82)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4496,(R (R Z7629 u46 46) u110 110),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z1919 u102 102),(R Z5169 u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2870,(R (R Z6154 u46 46) u110 110),Z2870,Z2870⟩⟩,⟨⟨(R u86 Z281 86),Z3797,Z7006,(R u86 Z281 86)⟩,⟨Z1271,(R Z4733 u72 72),Z7756,Z1271⟩,⟨Z2095,(R (R Z5532 u26 26) u96 96),Z2095,Z2095⟩,⟨(R u127 Z3062 127),(R (R Z6434 u46 46) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4032 u72 72),(R Z7191 u82 82),(R u106 Z505 106)⟩,⟨Z1455,(R Z4860 u72 72),Z1455,Z1455⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5712 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u110 110),(R (R Z6616 u46 46) u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨Z677,(R (R Z4326 u87 87) u96 96),Z7330,Z677⟩,⟨(R u106 Z1753 106),Z5000,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2624 113),Z5958,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3417,(R Z6758 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R Z6910 u82 82),(R u65 Z127 65)⟩,⟨(R Z969 u87 87),(R Z4538 u96 96),(R (R Z7663 u46 46) u110 110),(R Z969 u87 87)⟩,⟨(R (R u38 Z1948 38) u46 46),(R (R Z5440 u87 87) u120 120),(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u49 Z2932 49),(R Z6199 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z364,Z3849,(R (R Z7032 u46 46) u110 110),Z364⟩,⟨Z1327,(R Z4756 u72 72),(R (R Z7783 u46 46) u110 110),Z1327⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5572 u26 26),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3105 108),Z6483,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4074,(R Z7232 u82 82),(R u79 Z555 79)⟩,⟨Z1495,(R Z4893 u72 72),Z1495,Z1495⟩,⟨(R u49 Z2511 49),(R Z5749 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z6662,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z722 u110 110),(R Z4366 u87 87),Z7369,(R Z722 u110 110)⟩,⟨Z1808,Z5034,Z1808,Z1808⟩,⟨(R Z2672 u20 20),Z6007,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3464,Z6807,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,Z6841,(R u65 Z23 65)⟩,⟨(R u79 Z750 79),(R Z4414 u26 26),Z7458,(R u79 Z750 79)⟩,⟨(R Z1843 u44 44),(R Z5102 u26 26),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2738 113),Z6066,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3704,Z6960,(R u84 Z187 84)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z4588,Z7703,(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2030,(R Z5471 u87 87),Z2030,Z2030⟩,⟨(R u106 Z2997 106),Z6260,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,Z7129,(R u65 Z446 65)⟩,⟨Z1371,(R (R (R Z4815 u26 26) u72 72) u96 96),(R (R Z7827 u46 46) u110 110),Z1371⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5614 u120 120),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3162 127),Z6547,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4134 u26 26),(R Z7256 u82 82),(R u108 Z604 108)⟩,⟨(R u86 Z1544 86),(R Z4953 u87 87),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2541,Z5824,Z2541,Z2541⟩,⟨(R u127 Z3291 127),(R Z6714 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,Z6860,(R u1 Z40 1)⟩,⟨(R u79 Z785 79),Z4456,(R (R Z7593 u46 46) u110 110),(R u79 Z785 79)⟩,⟨(R u108 Z1861 108),(R Z5138 u96 96),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2806,Z6110,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),Z3761,Z6984,(R u65 Z233 65)⟩,⟨Z1235,(R Z4700 u120 120),Z7740,Z1235⟩,⟨Z2047,(R Z5515 u26 26),Z2047,Z2047⟩,⟨(R u63 Z3025 63),(R (R Z6335 u46 46) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z491,(R (R Z3994 u26 26) u72 72),(R (R Z7167 u46 46) u110 110),Z491⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4839 u72 72),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2319 u46 46),Z5666,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3201 u46 46),Z6580,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4180 u120 120),(R Z7280 u82 82),(R u79 Z645 79)⟩,⟨Z1659,(R Z4978 u26 26),Z1659,Z1659⟩,⟨(R u113 Z2575 113),(R Z5872 u120 120),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,Z6740,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R Z6884 u82 82),(R u1 Z91 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4504 u120 120),Z7643,(R (R Z889 u22 22) u26 26)⟩,⟨(R u38 Z1925 38),Z5192,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R Z2883 u24 24),Z6159,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z3814,(R (R Z7012 u46 46) u110 110),(R u15 Z302 15)⟩,⟨Z1282,(R Z4739 u72 72),(R (R Z7765 u46 46) u110 110),Z1282⟩,⟨(R Z2105 u42 42),(R (R Z5538 u26 26) u96 96),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3073,Z6444,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4040 u72 72) u120 120),(R Z7195 u82 82),(R u15 Z517 15)⟩,⟨Z1465,(R (R Z4865 u72 72) u120 120),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5716 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),Z6631,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4332 u87 87),Z7344,(R Z693 u46 46)⟩,⟨Z1770,(R Z5006 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2635 113),Z5968,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3434,(R Z6763 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3661,(R Z6915 u82 82),Z139⟩,⟨(R u84 Z1004 84),(R (R Z4544 u96 96) u120 120),(R (R Z7674 u46 46) u110 110),(R u84 Z1004 84)⟩,⟨Z2001,(R Z5444 u87 87),Z2001,Z2001⟩,⟨(R u113 Z2947 113),(R Z6207 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3861,(R Z7043 u82 82),(R Z377 u24 24)⟩,⟨(R Z1336 u82 82),(R Z4762 u72 72),(R (R Z7793 u46 46) u110 110),(R Z1336 u82 82)⟩,⟨Z2189,(R (R Z5581 u26 26) u120 120),Z2189,Z2189⟩,⟨(R u108 Z3113 108),Z6498,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z565,(R Z4079 u96 96),(R Z7237 u82 82),Z565⟩,⟨Z1500,(R Z4899 u72 72),Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z5762,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z6670,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4374 u26 26),Z7386,(R u15 Z728 15)⟩,⟨Z1813,(R Z5051 u120 120),Z1813,Z1813⟩,⟨(R u84 Z2683 84),(R (R Z6016 u46 46) u110 110),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3489,(R (R Z6814 u46 46) u110 110),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z6846,(R u65 Z27 65)⟩,⟨(R u79 Z757 79),(R Z4420 u26 26),(R (R Z7475 u46 46) u110 110),(R u79 Z757 79)⟩,⟨Z1847,(R Z5109 u26 26),Z1847,Z1847⟩,⟨(R u113 Z2745 113),Z6078,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3719,(R (R Z6967 u46 46) u110 110),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4636,Z7715,(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u38 Z2034 38),(R (R Z5496 u87 87) u120 120),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z3004,(R (R Z6279 u46 46) u110 110),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z452 65),(R Z3915 u87 87),Z7135,(R u65 Z452 65)⟩,⟨Z1389,(R (R Z4821 u26 26) u72 72),Z7831,Z1389⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5630,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3166 127),Z6558,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4142,(R Z7262 u82 82),(R u108 Z611 108)⟩,⟨Z1553,(R Z4962 u87 87),Z1553,Z1553⟩,⟨(R u49 Z2545 49),(R Z5835 u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,Z6722,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R (R Z6865 u46 46) u110 110),(R u1 Z44 1)⟩,⟨Z811,Z4464,Z7603,Z811⟩,⟨Z1871,(R Z5146 u96 96),Z1871,Z1871⟩,⟨(R u63 Z2820 63),Z6130,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z244,Z3765,Z6993,Z244⟩,⟨(R Z1259 u26 26),(R Z4712 u120 120),Z7746,(R Z1259 u26 26)⟩,⟨Z2061,(R Z5520 u26 26),Z2061,Z2061⟩,⟨(R u63 Z3036 63),Z6406,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z497,(R Z4002 u72 72),(R Z7178 u82 82),Z497⟩,⟨(R u84 Z1428 84),(R Z4848 u72 72),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2343 u110 110),Z5670,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3210,Z6590,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z656 79),Z4188,(R (R (R Z7288 u46 46) u82 82) u110 110),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4983,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),Z5919,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3393,Z6746,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3635,Z6894,(R u1 Z103 1)⟩,⟨Z936,(R Z4514 u96 96),Z7649,Z936⟩,⟨(R u38 Z1931 38),(R (R Z5423 u26 26) u87 87),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2914 49),(R Z6172 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3829,(R (R Z7018 u46 46) u110 110),(R u15 Z314 15)⟩,⟨Z1287,(R Z4745 u72 72),Z7769,Z1287⟩,⟨(R u106 Z2113 106),(R Z5543 u26 26),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3089,Z6454,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z530 15),(R Z4048 u72 72),(R Z7216 u82 82),(R u15 Z530 15)⟩,⟨Z1471,(R Z4879 u72 72),Z1471,Z1471⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5731 u96 96),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3241 63),Z6642,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z705,(R Z4350 u87 87),Z7355,Z705⟩,⟨Z1786,(R Z5011 u96 96),Z1786,Z1786⟩,⟨Z2652,Z5986,Z2652,Z2652⟩,⟨Z3451,Z6778,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z152,Z3672,Z6921,Z152⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4551 u96 96),Z7685,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2007,(R Z5452 u87 87),Z2007,Z2007⟩,⟨(R u113 Z2956 113),(R (R (R Z6218 u46 46) u82 82) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R Z7051 u82 82),(R u1 Z408 1)⟩,⟨Z1341,(R (R (R Z4799 u26 26) u72 72) u87 87),Z7800,Z1341⟩,⟨(R u108 Z2223 108),(R (R Z5585 u26 26) u120 120),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3119,(R (R Z6518 u46 46) u110 110),Z3119,Z3119⟩⟩,⟨⟨Z576,Z4098,(R Z7242 u82 82),Z576⟩,⟨Z1516,(R Z4906 u87 87),Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z5767,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R (R Z6694 u46 46) u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4379 u26 26) u96 96),(R (R Z7419 u46 46) u110 110),(R u15 Z734 15)⟩,⟨Z1818,Z5056,Z1818,Z1818⟩,⟨(R u84 Z2693 84),Z6026,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3496,Z6820,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,Z6829,(R u1 Z9 1)⟩,⟨(R u79 Z742 79),(R Z4400 u26 26),(R (R Z7449 u46 46) u110 110),(R u79 Z742 79)⟩,⟨Z1825,(R Z5092 u87 87),Z1825,Z1825⟩,⟨(R u49 Z2707 49),Z6040,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3684,Z6930,(R Z165 u20 20)⟩,⟨Z1038,Z4574,Z7694,Z1038⟩,⟨Z2016,(R (R Z5460 u87 87) u96 96),Z2016,Z2016⟩,⟨(R Z2987 u26 26),(R Z6226 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z423 1),Z3878,Z7080,(R u1 Z423 1)⟩,⟨Z1355,(R (R Z4807 u72 72) u87 87),(R (R Z7813 u46 46) u110 110),Z1355⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5598 u96 96),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3128 63),Z6535,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4110 u120 120),(R Z7248 u82 82),(R Z589 u44 44)⟩,⟨(R u86 Z1531 86),Z4911,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2533 113),(R Z5780 u120 120),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R (R Z6699 u46 46) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3557,(R (R Z6852 u46 46) u110 110),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),Z4430,Z7567,(R u15 Z762 15)⟩,⟨(R u108 Z1853 108),(R Z5116 u96 96),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u38 Z2761 38),(R (R Z6088 u46 46) u110 110),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3735,Z6975,(R u1 Z211 1)⟩,⟨Z1141,(R Z4682 u120 120),(R (R Z7729 u46 46) u110 110),Z1141⟩,⟨Z2040,(R Z5505 u87 87),Z2040,Z2040⟩,⟨(R u106 Z3010 106),Z6310,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z480 u26 26),Z3970,(R (R Z7148 u46 46) u110 110),(R Z480 u26 26)⟩,⟨Z1400,(R (R Z4827 u72 72) u96 96),Z7840,Z1400⟩,⟨(R u108 Z2293 108),(R Z5653 u96 96),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3186,Z6566,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z621 15),Z4152,(R Z7270 u82 82),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4967 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R Z5860 u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3324,Z6729,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3602,Z6871,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4490,Z7616,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,(R Z5154 u120 120),Z1911,Z1911⟩,⟨(R u127 Z2849 127),Z6142,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z258,Z3793,Z7000,Z258⟩,⟨Z1265,(R Z4726 u120 120),Z7752,Z1265⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z5529 u26 26) u120 120),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3056 127),Z6418,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z502,(R Z4020 u72 72),(R Z7186 u82 82),Z502⟩,⟨(R Z1443 u96 96),(R (R (R Z4856 u72 72) u96 96) u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5706 u120 120),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,Z6600,Z3225,Z3225⟩⟩,⟨⟨Z669,(R Z4322 u87 87),Z7297,Z669⟩,⟨Z1712,Z4992,Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z5943,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3403,(R Z6755 u82 82),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R Z6905 u82 82),(R u65 Z117 65)⟩,⟨(R u84 Z952 84),(R Z4530 u96 96),Z7657,(R u84 Z952 84)⟩,⟨(R u38 Z1943 38),(R (R Z5430 u26 26) u87 87),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2927 49),(R Z6194 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3843,Z7025,(R (R Z349 u72 72) u87 87)⟩,⟨Z1321,(R Z4750 u72 72),Z7779,Z1321⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5550 u26 26),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R Z3096 u44 44),Z6470,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4068 u26 26),(R Z7228 u82 82),(R u79 Z545 79)⟩,⟨Z1491,(R Z4890 u72 72),Z1491,Z1491⟩,⟨(R u108 Z2499 108),(R Z5743 u96 96),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u127 Z3249 127),(R (R Z6658 u46 46) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4360 u87 87) u120 120),Z7364,(R Z719 u110 110)⟩,⟨Z1796,Z5020,Z1796,Z1796⟩,⟨(R Z2669 u20 20),Z5998,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,(R (R Z6789 u46 46) u110 110),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,Z6836,(R u65 Z20 65)⟩,⟨(R u79 Z747 79),(R (R Z4410 u26 26) u120 120),Z7454,(R u79 Z747 79)⟩,⟨Z1834,(R (R Z5099 u87 87) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2731 113),Z6058,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3699,(R (R Z6942 u46 46) u110 110),(R u84 Z181 84)⟩,⟨(R u86 Z1058 86),(R Z4579 u120 120),Z7698,(R u86 Z1058 86)⟩,⟨Z2027,(R Z5468 u87 87),Z2027,Z2027⟩,⟨(R (R Z2991 u26 26) u42 42),Z6251,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R (R Z7114 u46 46) u110 110),(R u65 Z434 65)⟩,⟨Z1366,(R (R Z4812 u72 72) u87 87),Z7820,Z1366⟩,⟨(R u108 Z2275 108),(R Z5606 u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3152 127),Z6542,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4120,(R (R (R Z7253 u46 46) u82 82) u110 110),(R u108 Z595 108)⟩,⟨(R u86 Z1535 86),Z4919,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2537 113),(R Z5786 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),Z6710,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z6856,(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z4448,Z7586,(R u15 Z766 15)⟩,⟨(R u108 Z1858 108),Z5134,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u86 Z2788 86),(R Z6102 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3758,Z6981,(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),Z4692,(R (R Z7737 u46 46) u110 110),(R Z1153 u24 24)⟩,⟨(R u38 Z2044 38),(R Z5509 u26 26),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u63 Z3019 63),Z6318,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z3980 u72 72),Z7156,(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z4835 u72 72) u120 120),(R (R Z7851 u46 46) u110 110),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2315,(R (R Z5660 u96 96) u120 120),Z2315,Z2315⟩,⟨(R Z3198 u46 46),Z6575,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z632 15),Z4174,(R Z7276 u82 82),(R u15 Z632 15)⟩,⟨Z1629,(R Z4975 u26 26),Z1629,Z1629⟩,⟨(R u113 Z2570 113),Z5864,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3335,Z6735,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R (R Z6880 u46 46) u110 110),Z88⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4498,Z7633,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z1920 u102 102),Z5189,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2871,(R (R Z6155 u46 46) u110 110),Z2871,Z2871⟩⟩,⟨⟨(R u86 Z290 86),Z3799,Z7007,(R u86 Z290 86)⟩,⟨Z1274,(R (R Z4736 u72 72) u87 87),Z7757,Z1274⟩,⟨Z2096,(R (R Z5534 u26 26) u96 96),Z2096,Z2096⟩,⟨(R u127 Z3063 127),(R (R Z6436 u46 46) u110 110),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z506,(R Z4034 u72 72),(R Z7192 u82 82),Z506⟩,⟨Z1456,(R Z4862 u72 72),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5713 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u110 110),Z6622,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨Z682,(R (R Z4327 u87 87) u96 96),Z7332,Z682⟩,⟨(R u106 Z1758 106),Z5001,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2632 113),Z5959,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R (R (R Z6760 u46 46) u82 82) u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,(R Z6911 u82 82),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4540 u96 96),(R (R Z7669 u46 46) u110 110),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5441 u87 87),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u113 Z2940 113),(R Z6200 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,Z3854,(R (R Z7033 u46 46) u110 110),Z366⟩,⟨Z1330,(R (R Z4757 u72 72) u96 96),Z7784,Z1330⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5574 u26 26) u120 120),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3108,Z6486,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),Z4076,(R (R (R Z7234 u46 46) u82 82) u110 110),(R u79 Z556 79)⟩,⟨Z1496,(R Z4894 u72 72),Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R (R Z5750 u96 96) u120 120),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),Z6663,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z723 u110 110),(R Z4368 u87 87),Z7370,(R Z723 u110 110)⟩,⟨Z1809,Z5042,Z1809,Z1809⟩,⟨(R Z2673 u20 20),(R (R Z6013 u46 46) u110 110),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3465,Z6808,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z6842,(R u65 Z24 65)⟩,⟨(R u79 Z751 79),(R Z4415 u26 26),Z7460,(R u79 Z751 79)⟩,⟨(R Z1844 u44 44),(R Z5103 u26 26),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2739 113),Z6068,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3706,Z6961,(R Z189 u72 72)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4628,(R (R Z7708 u46 46) u110 110),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u38 Z2031 38),(R Z5472 u87 87),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2998,Z6264,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z447 65),Z3886,Z7130,(R u65 Z447 65)⟩,⟨Z1381,(R (R Z4816 u26 26) u72 72),(R (R Z7828 u46 46) u110 110),Z1381⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5615,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3163 127),(R (R Z6554 u46 46) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4136 u26 26),(R Z7258 u82 82),(R u108 Z606 108)⟩,⟨Z1545,(R Z4954 u87 87),Z1545,Z1545⟩,⟨(R u49 Z2542 49),Z5826,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3293 127),Z6718,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,Z6861,(R u1 Z41 1)⟩,⟨(R u79 Z788 79),(R Z4458 u120 120),Z7594,(R u79 Z788 79)⟩,⟨(R u108 Z1862 108),(R Z5140 u96 96),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u63 Z2808 63),Z6119,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R (R Z6988 u46 46) u110 110),(R u65 Z237 65)⟩,⟨Z1247,Z4704,Z7741,Z1247⟩,⟨Z2048,(R Z5517 u26 26),Z2048,Z2048⟩,⟨(R u63 Z3030 63),(R (R Z6336 u46 46) u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u106 Z492 106),(R (R Z3996 u26 26) u72 72),(R (R Z7168 u46 46) u110 110),(R u106 Z492 106)⟩,⟨(R u84 Z1422 84),(R Z4843 u72 72),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2338,Z5667,Z2338,Z2338⟩,⟨(R Z3202 u46 46),(R (R Z6586 u46 46) u110 110),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u79 Z646 79),Z4182,(R Z7281 u82 82),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4979,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2593 u82 82),Z5895,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3357,Z6741,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,Z6889,(R u1 Z92 1)⟩,⟨Z917,Z4506,Z7644,Z917⟩,⟨(R u38 Z1927 38),(R (R Z5419 u26 26) u87 87),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2884 u24 24),Z6162,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z305 15),Z3823,Z7013,(R u15 Z305 15)⟩,⟨Z1283,(R (R Z4740 u72 72) u96 96),Z7766,Z1283⟩,⟨(R Z2107 u42 42),(R (R (R Z5539 u26 26) u96 96) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3080,Z6446,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z518 15),(R Z4042 u72 72),(R (R (R Z7198 u46 46) u82 82) u110 110),(R u15 Z518 15)⟩,⟨Z1466,(R Z4866 u72 72),Z1466,Z1466⟩,⟨Z2454,(R Z5726 u96 96),Z2454,Z2454⟩,⟨(R u63 Z3235 63),(R (R Z6638 u46 46) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4340 u87 87),Z7347,(R Z694 u46 46)⟩,⟨Z1773,(R Z5008 u96 96),Z1773,Z1773⟩,⟨(R u113 Z2636 113),Z5970,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3436,Z6769,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3665,(R Z6916 u82 82),Z141⟩,⟨(R u84 Z1005 84),(R Z4546 u96 96),(R (R Z7682 u46 46) u110 110),(R u84 Z1005 84)⟩,⟨Z2002,(R Z5448 u87 87),Z2002,Z2002⟩,⟨(R u113 Z2952 113),(R Z6210 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3862,(R Z7046 u82 82),(R Z378 u24 24)⟩,⟨(R Z1338 u82 82),(R (R Z4765 u72 72) u120 120),Z7794,(R Z1338 u82 82)⟩,⟨(R Z2212 u44 44),(R Z5582 u26 26),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u108 Z3114 108),Z6506,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z567,(R Z4080 u96 96),(R Z7238 u82 82),Z567⟩,⟨Z1503,(R (R Z4901 u72 72) u120 120),Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z5763,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R (R Z6690 u46 46) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4376 u26 26),(R (R Z7392 u46 46) u110 110),(R u15 Z730 15)⟩,⟨Z1814,Z5052,Z1814,Z1814⟩,⟨Z2687,Z6018,Z2687,Z2687⟩,⟨Z3491,Z6816,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,Z6847,(R u65 Z28 65)⟩,⟨Z758,Z4422,(R (R Z7483 u46 46) u110 110),Z758⟩,⟨Z1848,(R Z5111 u26 26),Z1848,Z1848⟩,⟨Z2750,Z6079,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3721,Z6969,(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4640 u120 120),Z7716,(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2036,(R (R Z5500 u87 87) u120 120),Z2036,Z2036⟩,⟨Z3006,(R (R Z6280 u46 46) u110 110),Z3006,Z3006⟩⟩,⟨⟨Z455,(R Z3918 u26 26),Z7138,Z455⟩,⟨Z1390,(R (R Z4822 u26 26) u72 72),Z7832,Z1390⟩,⟨(R u108 Z2285 108),(R Z5647 u120 120),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3175,Z6559,Z3175,Z3175⟩⟩,⟨⟨Z612,Z4144,(R Z7263 u82 82),Z612⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4963 u87 87) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),Z5853,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z6724,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,Z6866,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4468,(R (R Z7608 u46 46) u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1873 38),(R Z5147 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2821 63),Z6131,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z247,Z3767,Z6994,Z247⟩,⟨(R Z1260 u26 26),Z4716,Z7747,(R Z1260 u26 26)⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z5521 u26 26) u96 96),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u63 Z3037 63),Z6407,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4004 u72 72),(R Z7179 u82 82),(R u106 Z498 106)⟩,⟨(R u84 Z1429 84),(R (R Z4849 u72 72) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2344 u110 110),Z5671,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3214,Z6591,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4314 u26 26) u87 87),(R (R (R Z7289 u46 46) u82 82) u110 110),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4987,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z5923,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3394,(R Z6748 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,(R (R Z6897 u46 46) u110 110),(R u1 Z104 1)⟩,⟨Z937,(R Z4515 u96 96),Z7650,Z937⟩,⟨(R u38 Z1934 38),(R (R Z5425 u26 26) u87 87),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2917 49),(R Z6174 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3830,Z7019,(R u15 Z317 15)⟩,⟨Z1315,(R Z4746 u72 72),(R (R Z7772 u46 46) u110 110),Z1315⟩,⟨(R u106 Z2115 106),(R Z5546 u26 26),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3092 u44 44),Z6455,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4052,(R Z7217 u82 82),(R u15 Z531 15)⟩,⟨Z1478,(R (R Z4880 u72 72) u120 120),Z1478,Z1478⟩,⟨(R Z2478 u46 46),(R Z5738 u96 96),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3242 63),Z6643,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z708,(R Z4352 u87 87),Z7356,Z708⟩,⟨Z1787,Z5016,Z1787,Z1787⟩,⟨Z2653,Z5990,Z2653,Z2653⟩,⟨Z3452,Z6782,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z156,Z3677,Z6922,Z156⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4552 u96 96),Z7688,(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2009,(R Z5453 u87 87),Z2009,Z2009⟩,⟨(R u113 Z2958 113),(R (R (R Z6219 u46 46) u82 82) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3868,Z7058,(R u1 Z411 1)⟩,⟨Z1343,(R (R Z4800 u72 72) u87 87),Z7801,Z1343⟩,⟨(R u108 Z2224 108),(R Z5586 u26 26),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3124,(R (R Z6520 u46 46) u110 110),Z3124,Z3124⟩⟩,⟨⟨Z579,Z4100,(R (R (R Z7244 u46 46) u82 82) u110 110),Z579⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z4907 u26 26),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2529 113),Z5774,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,(R (R Z6695 u46 46) u110 110),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4380 u26 26) u96 96),Z7433,(R u15 Z735 15)⟩,⟨Z1819,(R (R Z5088 u26 26) u87 87),Z1819,Z1819⟩,⟨(R Z2694 u120 120),Z6030,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3498,Z6822,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37480 ok37480)
