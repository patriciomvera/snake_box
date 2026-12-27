import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s33053 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440913) (lf 129755660517446) (lf 57349)) (node (lf 1826971) (lf 107214866939962) (lf 1826971) (lf 1826971)) (node (lf 12027664488512300269574) (lf 105564391079976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66528037642341) (lf 105014769418282) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 756683911430455428) (lf 3195205) (lf 9002893916859104002108) (lf 756683911430455428)) (node (lf 25841543503883) (lf 7822194185559232315408) (lf 25841543503883) (lf 25841543503883)) (node (lf 102158438020455122562727954) (lf 1008900882584829996) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194343) (lf 6272559592575707807752) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971768328) (lf 3441009) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1089973376620322962) (lf 1008906378532012056) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 119311441649815) (lf 8265069188806141919290) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147447) (lf 1098955282677432332) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054144109948558278664) (lf 123158389325848) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723839311901) (lf 8855256896282189807644) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827035) (lf 8265123246295321624660) (lf 1827035) (lf 1827035)) (node (lf 1056887) (lf 846767993437749286) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597587) (lf 3359007) (lf 134154915053656) (lf 1597587)) (node (lf 12953329821) (lf 954876383787122766) (lf 12953329821) (lf 12953329821)) (node (lf 12175328513094792527882) (lf 954855488033030184) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255283307) (lf 14497079384) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476787339) (lf 3457359) (lf 1044938474623041596) (lf 11476787339)) (node (lf 837765199746654346) (lf 8265069165716397735952) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 51133264076883) (lf 954858786567913518) (lf 51133264076883) (lf 51133264076883)) (node (lf 1657395039200723048) (lf 107761266884616) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258007) (lf 105561169854488) (lf 65424633258007) (lf 65424633258007)) (node (lf 66526426865689) (lf 8265069192104676802624) (lf 66526426865689) (lf 66526426865689)) (node (lf 66527500640313) (lf 107762072190996) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111123) (lf 1135014318951071772) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472877) (lf 864776898415689756) (lf 139101174472877) (lf 139101174472877)) (node (lf 942183) (lf 1135039055815180400) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 129753781469226) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1220741) (lf 3457325) (lf 8560262125584258891826) (lf 1220741)) (node (lf 30239724216359) (lf 1135024766928781398) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906463885) (lf 102266124582956) (lf 15906463885) (lf 15906463885)) (node (lf 68727060930667) (lf 103360469106748) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10537246859) (lf 3490139) (lf 1098989367538188362) (lf 10537246859)) (node (lf 15906218155) (lf 1134992876326060056) (lf 15906218155) (lf 15906218155)) (node (lf 64327672045637) (lf 9298023804341949300790) (lf 64327672045637) (lf 64327672045637)) (node (lf 7718199347) (lf 909801897694150664) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046450943836164) (lf 107214061027363) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953443865) (lf 1080981565829988376) (lf 35737953443865) (lf 35737953443865)) (node (lf 67626072694811) (lf 131955220676686) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980598971) (lf 1062930883168108564) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663780156267462668) (lf 963877534184423468) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222010401) (lf 9298113862040845713436) (lf 35738222010401) (lf 35738222010401)) (node (lf 7047258181) (lf 801717705861644300) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 11946131506) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13355901063) (lf 3178809) (lf 972892974139195448) (lf 13355901063)) (node (lf 1035927981531660455) (lf 9663873040) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1843407) (lf 117659287601196) (lf 1843407) (lf 1843407)) (node (lf 16980517101) (lf 1044946171204460618) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301985295) (lf 3228003) (lf 5301985295) (lf 5301985295)) (node (lf 131403384938639) (lf 954857684640038936) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098997070630109332) (lf 1008906380142968886) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 112434676557187077582389332) (lf 107761535320076) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838921751) (lf 981891930814890000) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 6715389547731715719196) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294557) (lf 138553095848026) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 8707836061681529323540) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 107214061633582) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 9297933724652820332584) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 846758100181942292) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 111063291478076) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 13556744266) (lf 155659)) (node (lf 1318945) (lf 13826023502) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 864783495485456424) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040680) (lf 1044940128319766570) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1138699) (lf 3342661) (lf 8560181066288524214332) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 819734305072136208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 133605361361107) (lf 7084369475098456277038) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943791) (lf 7748299118475156291592) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 3539313) (lf 9731940489) (lf 9731940489)) (node (lf 1466517) (lf 864793387331960856) (lf 1466517) (lf 1466517)) (node (lf 8191327264458147414166) (lf 1008908579166224442) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 846753701934104588) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 878296495806578716) (lf 1269787) (lf 1269787)) (node (lf 106115557187741) (lf 102265050841116) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976450695256) (lf 1080980466855444564) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1007727) (lf 8707709970787567370278) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 129757942218856) (lf 1409359877)) (node (lf 15101075617) (lf 1080977173353726030) (lf 15101075617) (lf 15101075617)) (node (lf 15772278987) (lf 1080956277599633448) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 15570821224) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3277139) (lf 9003056046445689634876) (lf 13624500363)) (node (lf 1053944579064422538) (lf 8265123208911926280208) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 51132995625029) (lf 8855446057362144362542) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194345) (lf 118756383326216) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 3375485) (lf 12013756563) (lf 12013756563)) (node (lf 135801968418983) (lf 14362001432) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987481624) (lf 9298113881832055013440) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 113643491687329514818043960) (lf 118757188632596) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 8043618171440365453450) (lf 954870334661230632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 117658213859356) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 12818907144) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 1044928579018096682) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 972880879511109688) (lf 1006706695)) (node (lf 88859811084653856798556166) (lf 1135026965952036954) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906414733) (lf 8855274919476792344620) (lf 15906414733) (lf 15906414733)) (node (lf 13429788193594314408036) (lf 945863680263340100) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537279629) (lf 3293533) (lf 1098993765584699474) (lf 10537279629)) (node (lf 15906349229) (lf 11274616856) (lf 15906349229) (lf 15906349229)) (node (lf 119311307530437) (lf 123157516910646) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662515) (lf 1098953083654471688) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408787) (lf 131954482479139) (lf 14295408787) (lf 14295408787)) (node (lf 11511308765289750265880) (lf 123153356161048) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 120410684874907) (lf 119860995244116) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250171) (lf 7969840197942238478356) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223348365) (lf 94566053412899) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705601568) (lf 981870488727535644) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906709733) (lf 909804096918732812) (lf 15906709733) (lf 15906709733)) (node (lf 17249050849) (lf 12616958008) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13745036271623) (lf 3473723) (lf 1062968266563715128) (lf 13745036271623)) (node (lf 1384489) (lf 6420169578360718196752) (lf 1384489) (lf 1384489)) (node (lf 1974497) (lf 138550008840236) (lf 1974497) (lf 1974497)) (node (lf 15906676909) (lf 118753631895640) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892722831) (lf 3178857) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664227982) (lf 819750793317302296) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 105565599039546) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798484) (lf 118756651761676) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429642887) (lf 1135014318145765392) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 8043555121041219354652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 16107110512) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245757) (lf 97867675353126) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778267) (lf 927848737836482614) (lf 778267) (lf 778267)) (node (lf 1459221260487139394) (lf 6863008542915004121128) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16577798375) (lf 945837291984273428) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 127555966140476) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 118761349382226) (lf 1138821)) (node (lf 6509830173) (lf 15033983072) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865442498) (lf 117659019165736) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033582820) (lf 12819333180) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2885804043) (lf 3293511) (lf 9002920938456868274236) (lf 2885804043)) (node (lf 129204361732267) (lf 8265006115321614434320) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953375891) (lf 113261375242286) (lf 120410953375891) (lf 120410953375891)) (node (lf 8855513644349823500462) (lf 747672311108517896) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 2007229) (lf 1080966172666970136) (lf 2007229) (lf 2007229)) (node (lf 1777753) (lf 113262583201856) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 91269397528596) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959644179) (lf 13087506460) (lf 3959644179) (lf 3959644179)) (node (lf 16980091067) (lf 8855274910680699322396) (lf 16980091067) (lf 16980091067)) (node (lf 12987084341976450662432) (lf 1135024762164019286) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 909407) (lf 11408965674) (lf 909407) (lf 909407)))) (node (node (node (lf 4630683653) (lf 3309863) (lf 1062947375842525234) (lf 4630683653)) (node (lf 1417385) (lf 981901280086278228) (lf 1417385) (lf 1417385)) (node (lf 15772246155) (lf 6863008545114027376684) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 16376127604) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559941) (lf 3408215) (lf 8707836088069808390212) (lf 15944059559941)) (node (lf 59926403964941) (lf 837755296490422296) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 8043618185729653817398) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248952553) (lf 134149546344456) (lf 17248952553) (lf 17248952553))) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 983064) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123159866687700) (lf 1008911877701107776) (lf 123159866687700) (lf 123159866687700)) (node (lf 8389615731) (lf 134150351650836) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537050976269) (lf 819749694678155308) (lf 33537050976269) (lf 33537050976269)) (node (lf 516155) (lf 10469965852) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 74773166784520) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 7969885246033140170794) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3227955) (lf 1098981670956531768) (lf 4765048839)) (node (lf 127005338443943) (lf 131954482544752) (lf 127005338443943) (lf 127005338443943)) (node (lf 43435743043599) (lf 7600923344060025405484) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314358828) (lf 1044942872669577284) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 6346382602072256233604) (lf 3408225) (lf 9003074076237361938520) (lf 6346382602072256233604)) (node (lf 25841409253391) (lf 1080956277062172696) (lf 25841409253391) (lf 25841409253391)) (node (lf 117112149942421) (lf 8265069186607118663734) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 6936642381429482881036) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295408773) (lf 878296495001272336) (lf 14295408773) (lf 14295408773)) (node (lf 67623924949035) (lf 138546787581976) (lf 67623924949035) (lf 67623924949035)) (node (lf 999919527894007962) (lf 138552693194836) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727732084845) (lf 882786896999645204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6936696433977169445004) (lf 878304193596047406) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1153027620231151776) (lf 9298167905236374257692) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16443613413) (lf 1044912086343999500) (lf 16443613413) (lf 16443613413)) (node (lf 17248821441) (lf 14093533240) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 22541666230281) (lf 3375425) (lf 1062977062656868408) (lf 22541666230281)) (node (lf 57728185999369) (lf 7822122127965194256400) (lf 57728185999369) (lf 57728185999369)) (node (lf 131956429406352) (lf 8855392013067104190508) (lf 131956429406352) (lf 131956429406352)) (node (lf 7584211023) (lf 1062977068226936936) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3178861) (lf 13892706439) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 954858784151683096) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 47834326425623) (lf 8855301948771138011194) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662549) (lf 134149814779916) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301653) (lf 107214597963800) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738222026797) (lf 9297933718055750565916) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861148) (lf 8265096221399022469198) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224653501) (lf 108862791794726) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 86441664369572614215221262) (lf 107214598504502) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 8855256902879259574312) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1044916484390510612) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 115461874925636) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 134154512400466) (lf 1204359)) (node (lf 4362346513) (lf 1597560) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 11275272232) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582760) (lf 13557555274) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9597722763) (lf 3244363) (lf 9002956967253887303740) (lf 9597722763)) (node (lf 102816082649227) (lf 123154966773776) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929188018558074372242) (lf 131953073193006) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577380161132323242088) (lf 7748398197666958622728) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570256915) (lf 3375481) (lf 5570256915) (lf 5570256915)) (node (lf 1499191) (lf 927847081589604376) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 123158187999296) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077785) (lf 765693306687799316) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361547) (lf 981891931620196380) (lf 10537361547) (lf 10537361547)) (node (lf 12953559213) (lf 7600923335263932383260) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1135026961187274842) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 115460130095146) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221568645) (lf 3260715) (lf 846774592655032370) (lf 13221568645)) (node (lf 1417349) (lf 981902379597906006) (lf 1417349) (lf 1417349)) (node (lf 1941707) (lf 8264961094718503436332) (lf 1941707) (lf 1941707)) (node (lf 16846250155) (lf 6376095800) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887652997285959254020) (lf 3277145) (lf 8560262136579375169606) (lf 9887652997285959254020)) (node (lf 11068532865973856059404) (lf 981870486713761816) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51133264076821) (lf 105565330604086) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679251) (lf 1062924286098341896) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 3383707) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524816023607) (lf 1008922871206674456) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 116562057658446) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 846758097833099284) (lf 8255135803) (lf 8255135803))) (node (node (lf 85835946946058649289785356) (lf 11543273516) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 8855364982673246896156) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 747674510333100044) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 103366038880306) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 1044942872669356088) (lf 13355786375)) (node (lf 127005875364007) (lf 702640708586242064) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714443) (lf 864785694508711980) (lf 16040714443) (lf 16040714443)) (node (lf 139104127639725) (lf 1062958370959122502) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3154255887) (lf 3514795) (lf 3154255887) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 819749693805658136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 134704738771093) (lf 9298122883533751631926) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867123) (lf 93467883945996) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1677910023) (lf 13087408144) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550600218) (lf 92369446043676) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 138552827412566) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329235005) (lf 945837291782946836) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 846763051944411276) (lf 963877534318641198) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 581699) (lf 7084324435803647606824) (lf 581699) (lf 581699)) (node (lf 2007269) (lf 12819005460) (lf 2007269) (lf 2007269)) (node (lf 3195139) (lf 15838576696) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92918464454791) (lf 3506497) (lf 7453367414664683094076) (lf 92918464454791)) (node (lf 15637749897) (lf 7822176171160722800656) (lf 15637749897) (lf 15637749897)) (node (lf 50033618214931) (lf 8265123224305089069100) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449927727) (lf 76974940848136) (lf 7449927727) (lf 7449927727))) (node (node (lf 9346855575561) (lf 3342701) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 837769590141796376) (lf 16308953267) (lf 16308953267)) (node (lf 119311441748167) (lf 123157785346106) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443547861) (lf 972854491232010252) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 113262784528408) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860077) (lf 6863008536317934354460) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 8265123242996786741326) (lf 778331) (lf 778331)) (node (lf 1153060609606975676) (lf 11140825126) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564833) (lf 963877535123947578) (lf 1564833) (lf 1564833)) (node (lf 1026937276495052932) (lf 102265856147496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 91265841201190) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 129755526299716) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90117) (lf 3457297) (lf 134153707094086) (lf 90117)) (node (lf 1237135) (lf 1135014320964337722) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 7822284270745919422504) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454227497) (lf 860290894329774122) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 92368171745412) (lf 3227973) (lf 7453376421863937851452) (lf 92368171745412)) (node (lf 58827026571307) (lf 8264916043329066860560) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410953392339) (lf 9298167914032467279916) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194319) (lf 81372987424776) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 3457393) (lf 9731956877) (lf 9731956877)) (node (lf 1548467) (lf 1080963973643681816) (lf 1548467) (lf 1548467)) (node (lf 135804250415255) (lf 8043735281518988918842) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896951) (lf 7231970430594467725324) (lf 7986896951) (lf 7986896951))) (node (node (lf 84628054252200188107210772) (lf 131954482479128) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570745373) (lf 819740902141902876) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827031) (lf 9298140914424935563348) (lf 1827031) (lf 1827031)) (node (lf 1056879) (lf 7969840207837843128358) (lf 1056879) (lf 1056879)))) (node (node (node (lf 873778601320824964) (lf 3473695) (lf 15570108508) (lf 873778601320824964)) (node (lf 15100813469) (lf 963883583041880142) (lf 15100813469) (lf 15100813469)) (node (lf 12175328519691862294538) (lf 9298113868637915480104) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742795) (lf 14967046232) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3490127) (lf 1062952873400959036) (lf 13624270987)) (node (lf 1053944579064430763) (lf 954842293893496848) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 48933972369477) (lf 9298113871936450363438) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657395039200706664) (lf 108860778528776) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14161191059) (lf 3539321) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 1135012667535654936) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769369) (lf 927847084408291392) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950943320) (lf 108861583835156) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12550627467) (lf 878304193193394216) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 9298023790048298139676) (lf 139101174472861) (lf 139101174472861)) (node (lf 942187) (lf 630578720997998600) (lf 942187) (lf 942187)) (node (lf 2056431) (lf 134151828045866) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 8707836078174203740210) (lf 13221666949)) (node (lf 56628540203047) (lf 1008926176385433690) (lf 56628540203047) (lf 56628540203047)) (node (lf 1941701) (lf 7600896322462261133356) (lf 1941701) (lf 1941701)) (node (lf 68727060930661) (lf 1044940129527726140) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11610988683) (lf 3178845) (lf 8560262143176444936274) (lf 11610988683)) (node (lf 130304812884139) (lf 774711497837576216) (lf 130304812884139) (lf 130304812884139)) (node (lf 51132995510293) (lf 113261912113206) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 945830694713180168) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046451145187332) (lf 116561319460899) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524816023593) (lf 1008926169741606936) (lf 66524816023593) (lf 66524816023593)) (node (lf 104576584825608357357961242) (lf 13825409102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 7305757411287486660628) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736230924) (lf 981891932693938220) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806208975238779568160) (lf 8043744272225569259548) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 846753702135431180) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 127555295051826) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 115454895603768) (lf 13356032135)) (node (lf 1035923583082487942) (lf 1008885487810838544) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1974479) (lf 123156845821996) (lf 1974479) (lf 1974479)) (node (lf 16175177901) (lf 1062960569982378058) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956875) (lf 3260771) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 1008900880973791256) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9002984002601856041108) (lf 9298167919530025418806) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724936103172250681444) (lf 108861046964236) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159251) (lf 1008913528579162128) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 94568469331996) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718605853) (lf 131956428636256) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 9002983966861419020308) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 1135014320159031342) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 6715398561528040243240) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 882786897200971796) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 115461338054716) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 127556905664586) (lf 286739)) (node (lf 2214830105) (lf 14228676692) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 9298023796645367906344) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196222757368004648) (lf 1062942977796333610) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1812045835) (lf 3162439) (lf 7969903270327254335548) (lf 1812045835)) (node (lf 90068884532266470469812234) (lf 102264245534736) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410819158163) (lf 819750797746552878) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911055) (lf 666607517815701512) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 3178869) (lf 10805715085) (lf 10805715085)) (node (lf 2007219) (lf 12482723864) (lf 2007219) (lf 2007219)) (node (lf 9076798002144061571222) (lf 9298167921729048674362) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 8560136003903971360780) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378259) (lf 878297595318222876) (lf 1946378259) (lf 1946378259)) (node (lf 139101174472891) (lf 7600896313666168111132) (lf 139101174472891) (lf 139101174472891)) (node (lf 12986944728738600517664) (lf 1135023662652391508) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1007711) (lf 8560262118987189125158) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630585349) (lf 3211559) (lf 134155988795496) (lf 4630585349)) (node (lf 319523) (lf 113262784872526) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 1134999473396580392) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 15838576703) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3293523) (lf 7969939303522319876164) (lf 7453250302387237781643)) (node (lf 1417261) (lf 756690501989793816) (lf 1417261) (lf 1417261)) (node (lf 64327672045651) (lf 1008901982096457774) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303419347177) (lf 9127559176) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161240211) (lf 3391869) (lf 14161240211) (lf 14161240211)) (node (lf 855784546461073558) (lf 14630469656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509781) (lf 963875881427320896) (lf 123709622509781) (lf 123709622509781)) (node (lf 113643749955258445145505848) (lf 9932865556) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1286173) (lf 981891932425502760) (lf 1286173) (lf 1286173)) (node (lf 139100905906333) (lf 119857237147676) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990885) (lf 9127583752) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 1098971775351849002) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3522863) (lf 103360267518008) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 1080987068958376032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129755929673868) (lf 837764096744439852) (lf 129755929673868) (lf 129755929673868)) (node (lf 13429734148749317144620) (lf 972885278027612228) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11611021453) (lf 3342685) (lf 1062968266563747928) (lf 11611021453)) (node (lf 15906218125) (lf 954855485616750616) (lf 15906218125) (lf 15906218125)) (node (lf 134704738771155) (lf 131953610063926) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577880275) (lf 8707908112678497615880) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 13087211555) (lf 10537312389) (lf 10537312389)) (node (lf 1531963) (lf 1135030259721961496) (lf 1531963) (lf 1531963)) (node (lf 138003407855771) (lf 123159530176596) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 846758099980615700) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638229) (lf 94566053601324) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705568800) (lf 9298140883638609985564) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 945832893937762316) (lf 16443580645) (lf 16443580645)) (node (lf 17249050817) (lf 13153894456) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13745036271621) (lf 3506491) (lf 127550328897592) (lf 13745036271621)) (node (lf 31338833174537) (lf 6862891436130552741904) (lf 31338833174537) (lf 31338833174537)) (node (lf 1843345) (lf 7822347323339725979692) (lf 1843345) (lf 1843345)) (node (lf 16980484269) (lf 127550328922204) (lf 16980484269) (lf 16980484269))) (node (node (lf 11745222795) (lf 3211625) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 837765192095219736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587207) (lf 7600923351756606799930) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250566740) (lf 9395994636) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429905047) (lf 107212852920344) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 8264916049926136627228) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556701) (lf 138554572243056) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067180221) (lf 11140530214) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 188431) (lf 954870335600754742) (lf 188431) (lf 188431)) (node (lf 1459212463387459588) (lf 7084369471799921393704) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638257863) (lf 972858889748545556) (lf 15638257863) (lf 15638257863)) (node (lf 3178761) (lf 129754989428796) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3424537) (lf 14093615186) (lf 1204357)) (node (lf 2214797329) (lf 16107044899) (lf 2214797329) (lf 2214797329)) (node (lf 963883583311200390) (lf 119858042454056) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080992019110461608) (lf 13154902084) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033287691) (lf 3342663) (lf 7969939299124273365052) (lf 5033287691)) (node (lf 102815948431499) (lf 864770301345923088) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092909203) (lf 116559910174766) (lf 133605092909203) (lf 133605092909203)) (node (lf 1974385) (lf 8707610875103090622472) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 3309941) (lf 1543675923) (lf 1543675923)) (node (lf 16443220117) (lf 102262634922008) (lf 16443220117) (lf 16443220117)) (node (lf 66526426882133) (lf 116561118134336) (lf 66526426882133) (lf 66526426882133)) (node (lf 1112522164304265398) (lf 7969741118750436147220) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 6107389979) (lf 927848736091652124) (lf 6107389979) (lf 6107389979)) (node (lf 103916399599773) (lf 837755300651417628) (lf 103916399599773) (lf 103916399599773)) (node (lf 17248821465) (lf 8855446081551400173658) (lf 17248821465) (lf 17248821465)) (node (lf 909375) (lf 103365502009386) (lf 909375) (lf 909375)))) (node (node (node (lf 9463472261) (lf 3326247) (lf 7231970451485188653106) (lf 9463472261)) (node (lf 15369347241) (lf 1008922877850550356) (lf 15369347241) (lf 15369347241)) (node (lf 129207314800843) (lf 7084369473998944649260) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 16375513183) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 3424599) (lf 9002983993249698086980) (lf 24740957921293)) (node (lf 59927477723149) (lf 864776894657298456) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158293) (lf 8264979114614571089974) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837160) (lf 846751500763332616) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 15944596496403) (lf 3506557) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 16912449560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564376788) (lf 9298167925027583557696) (lf 14564376788) (lf 14564376788)) (node (lf 8389615723) (lf 7748434233061047418900) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129237020685) (lf 878301994438541356) (lf 51129237020685) (lf 51129237020685)) (node (lf 516151) (lf 138548935098396) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 1044940126038065160) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 9002956957358282653738) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3277107) (lf 945863679390810168) (lf 9597689991)) (node (lf 100616656707719) (lf 1135039060579942512) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322920488879339945998) (lf 7822284272944942678060) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091627) (lf 1062957271447494724) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3440993) (lf 9003074085033454960744) (lf 1171471)) (node (lf 61026049777679) (lf 92367030124568) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470319253) (lf 927841586850152502) (lf 134704470319253) (lf 134704470319253)) (node (lf 16309182643) (lf 7969660049559096819724) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 878297594512916496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924883483) (lf 6715371533333206204444) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126021967331868826) (lf 123159664394326) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 70926889558125) (lf 8707745989688981749780) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 720662262378037388) (lf 13087653934) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140750441922720) (lf 1080949680529866780) (lf 140750441922720) (lf 140750441922720)) (node (lf 15906676933) (lf 1062926485121916940) (lf 15906676933) (lf 15906676933)) (node (lf 1157563658807279808) (lf 14496235576) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 9739988966106397196292) (lf 3408193) (lf 1099005860212703288) (lf 9739988966106397196292)) (node (lf 11342766217) (lf 8264843985735028801552) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 954857687056285740) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 1062977062656868447) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3244397) (lf 13892968591) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 1008901980485435416) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103366625961301253300994070) (lf 864793391090106426) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461525) (lf 801717703244398604) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 48929945346069) (lf 107214866432024) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738222026781) (lf 7600842270470639566876) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492372788973043740) (lf 9298113889528636407886) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527037) (lf 111061815083046) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319067) (lf 1135014320695902262) (lf 1319067) (lf 1319067)) (node (lf 15369674949) (lf 819747499211669544) (lf 15369674949) (lf 15369674949)) (node (lf 16577781959) (lf 1062930883168428052) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 118760409858116) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 14496268376) (lf 1597575)) (node (lf 6509830161) (lf 16912449571) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 138549740404776) (lf 1663051) (lf 1663051)) (node (lf 131957033566376) (lf 13556768842) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 10403029131) (lf 3260747) (lf 972880879779774524) (lf 10403029131)) (node (lf 129205167055019) (lf 131951059927056) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929206032956583854226) (lf 11677925422) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13577380161132323242088) (lf 97865662087176) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570453523) (lf 3424633) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 963875879145439256) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 131954281152576) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077753) (lf 9002776801278559600660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550643867) (lf 1008913529384468508) (lf 12550643867) (lf 12550643867)) (node (lf 12953559197) (lf 7822284264148849655836) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 1080987063925211232) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 118758665027626) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000375941) (lf 3309867) (lf 8560136024794692288562) (lf 10000375941)) (node (lf 1876141) (lf 1008923977362178134) (lf 1876141) (lf 1876141)) (node (lf 1663117) (lf 819749698234925100) (lf 1663117) (lf 1663117)) (node (lf 15772246187) (lf 127556167467064) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652997286160605188) (lf 3342681) (lf 8707836089169320017990) (lf 9887652997286160605188)) (node (lf 11068532865973856059404) (lf 1008892084880637976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327403610181) (lf 7600923349557583544374) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679219) (lf 8707709954294892953608) (lf 7852679219) (lf 7852679219))) (node (node (lf 83418980732527781374738436) (lf 3408255) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772715033) (lf 1080980466318344216) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398278219) (lf 117661569302606) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 972858889278521364) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 13087637548) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 8043735265026314502172) (lf 1564855) (lf 1564855)) (node (lf 1089999768121016514) (lf 765688908842614796) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658034801) (lf 111062620389426) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208351879) (lf 3424567) (lf 1062957271447273528) (lf 11208351879)) (node (lf 127005338427527) (lf 756683904919994384) (lf 127005338427527) (lf 127005338427527)) (node (lf 16040714439) (lf 9298023798844391161900) (lf 16040714439) (lf 16040714439)) (node (lf 15906726061) (lf 945866978798223434) (lf 15906726061) (lf 15906726061))) (node (node (lf 5301739535) (lf 3539297) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 837764092583575576) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470204565) (lf 8265123229802647207990) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867109) (lf 97865930522636) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3691192343) (lf 927848735286345744) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 8264898035527627112476) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057755) (lf 123159932829786) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 8707809040083765051412) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 846764701413179532) (lf 981891932828155950) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 614467) (lf 94569274638376) (lf 614467) (lf 614467)) (node (lf 1876165) (lf 9932890132) (lf 1876165) (lf 1876165)) (node (lf 3219847) (lf 16375513144) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454789) (lf 3522881) (lf 7748515319844572790844) (lf 92918464454789)) (node (lf 127554691580040) (lf 8264898028930557345808) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020456222141603906) (lf 981879284820557868) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 630578718380752904) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224988445433233416) (lf 3211631) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12550824083) (lf 864791188308672536) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415315) (lf 131953878499386) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980628) (lf 76971988418572) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945329673) (lf 116561319460888) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570860061) (lf 7084369465202851627036) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 8855446074954330406990) (lf 778327) (lf 778327)) (node (lf 1153060609606910140) (lf 127554489745446) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1269911) (lf 981891933633462330) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 8264979106917989695528) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1062940778773078054) (lf 1908841) (lf 1908841)) (node (lf 3326221) (lf 134153572876356) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155653) (lf 3490065) (lf 115462277578826) (lf 155653)) (node (lf 1564815) (lf 13087801408) (lf 1564815) (lf 1564815)) (node (lf 12027736550504384708614) (lf 8265006128515753967656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 882798991828877354) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 92368641532038) (lf 3260741) (lf 7969885255928744820796) (lf 92368641532038)) (node (lf 32438747488267) (lf 95667175669776) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092925651) (lf 1080958476622889004) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194287) (lf 666607515399782408) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3482023) (lf 9731956873) (lf 9731956873)) (node (lf 12685041813) (lf 100063611633688) (lf 12685041813) (lf 12685041813)) (node (lf 118211661586583) (lf 9298113878533520130106) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 7748479264659274694668) (lf 7986798647) (lf 7986798647))) (node (node (lf 84628054252200188107210760) (lf 13087211544) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559227) (lf 9297978754052024352796) (lf 12953559227) (lf 12953559227)) (node (lf 1827023) (lf 8855446078252865290324) (lf 1827023) (lf 1827023)) (node (lf 1056863) (lf 846767995585265702) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1089541) (lf 3490079) (lf 15838576732) (lf 1089541)) (node (lf 12953329809) (lf 981897981551394894) (lf 12953329809) (lf 12953329809)) (node (lf 99740291233317385788735498) (lf 1008898683561574440) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 1564764) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3162451) (lf 1098981670956793916) (lf 11476885643)) (node (lf 1053937981860438154) (lf 9298113855443775946768) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 64327403610195) (lf 8265105211006091182126) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192107241) (lf 111059801817096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 13825064984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449987498068) (lf 7896161332227578953792) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955258445950943288) (lf 111060607123476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14698111115) (lf 11274616867) (lf 14698111115) (lf 14698111115)) (node (lf 12684992669) (lf 113260167282716) (lf 12684992669) (lf 12684992669)) (node (lf 106994141370981130044981282) (lf 666607518017028104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 801734195918815274) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1613957) (lf 3408175) (lf 1098976173398655026) (lf 1613957)) (node (lf 56628540137479) (lf 1080983770423492698) (lf 56628540137479) (lf 56628540137479)) (node (lf 1613965) (lf 7822257251347178405932) (lf 1613965) (lf 1613965)) (node (lf 62129722662957) (lf 891820484734795844) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9731940485) (lf 3244381) (lf 8707836095766389784658) (lf 9731940485)) (node (lf 130303739125901) (lf 783718697226534936) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327672045589) (lf 116560447045686) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332147) (lf 9002956938666584981512) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312403) (lf 117660831105059) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023577) (lf 1135026961187029016) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357895706) (lf 138552290541646) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 7453331363877431509012) (lf 16846315707) (lf 16846315707))) (node (node (lf 86322065875085) (lf 1008913530458210348) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705601592) (lf 9298122869240100470812) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 882782499154460684) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 129754318340146) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7305658333200028598407) (lf 3391803) (lf 118753430536248) (lf 7305658333200028598407)) (node (lf 1035927981128999046) (lf 79172890460176) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1695889) (lf 131952938975276) (lf 1695889) (lf 1695889)) (node (lf 16980484325) (lf 115455097012306) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956871) (lf 3309923) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260774) (lf 94566053412888) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1098995421161226388) (lf 1080963974181027894) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936103172250681428) (lf 111060070252556) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 14429642899) (lf 1080971122617221136) (lf 14429642899) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 7600833263271384809500) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057749) (lf 15033368672) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792886373586534460) (lf 1098959680724238356) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221207) (lf 878307492667850806) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 95668786282536) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 891794096455729172) (lf 6912794663) (lf 6912794663)) (node (lf 3318163) (lf 118759872987196) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 129755928952906) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 14362894422) (lf 2214830097) (lf 2214830097)) (node (lf 127007486173319) (lf 113260972589096) (lf 127007486173319) (lf 127007486173319)) (node (lf 132506789404841) (lf 12819251250) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885787659) (lf 3211591) (lf 909830484996472892) (lf 2885787659)) (node (lf 102816082665643) (lf 9297996761853464100880) (lf 102816082665643) (lf 102816082665643)) (node (lf 133604958691475) (lf 105564793733166) (lf 133604958691475) (lf 133604958691475)) (node (lf 16040911023) (lf 8707529810309797806088) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 3195253) (lf 10805715081) (lf 10805715081)) (node (lf 16443138197) (lf 981886979388424216) (lf 16443138197) (lf 16443138197)) (node (lf 9076798002144061472918) (lf 1080966173204283450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 972854491500707852) (lf 16577781975) (lf 16577781975))) (node (node (lf 3959660571) (lf 878301993364799516) (lf 3959660571) (lf 3959660571)) (node (lf 12685107373) (lf 7822257242551085383708) (lf 12685107373) (lf 12685107373)) (node (lf 106390194929471084095537184) (lf 8855446079352376918102) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 974959) (lf 8707908129171172032550) (lf 974959) (lf 974959)))) (node (node (node (lf 1409392645) (lf 3227943) (lf 134156257230956) (lf 1409392645)) (node (lf 352291) (lf 1135020368882270286) (lf 352291) (lf 352291)) (node (lf 15772377291) (lf 95669054717996) (lf 15772377291) (lf 15772377291)) (node (lf 16846266603) (lf 15839256684) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3342675) (lf 8707809066472044118084) (lf 1155085)) (node (lf 33538124898317) (lf 783712100156669976) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995624981) (lf 7084387493895012302902) (lf 51132995624981) (lf 51132995624981)) (node (lf 16175177961) (lf 127552476479496) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161436819) (lf 3416479) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220161190) (lf 15033171992) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123159866687700) (lf 8265123235300205346880) (lf 123159866687700) (lf 123159866687700)) (node (lf 113643749955257345633878072) (lf 127553281785876) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 33537051025429) (lf 878297596391964716) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298023808194401632412) (lf 123155772080156) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1876163) (lf 882780300131205128) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 9002857878166480322602) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 1044938474622779448) (lf 4764803079)) (node (lf 100617059377319) (lf 123158389522528) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 9297996777246626889772) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314407980) (lf 107758515617860) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10537246853) (lf 3318163) (lf 8707908156658962727000) (lf 10537246853)) (node (lf 1062952877763674252) (lf 963862685005709336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311307530389) (lf 12214796342) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880243) (lf 81373255860236) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670533) (lf 107212047581200) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064487979) (lf 131949449314328) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407790235) (lf 131955623329876) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 7748515297854340235284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914654638221) (lf 107213927415852) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115624304800) (lf 8855446047466539712540) (lf 106115624304800) (lf 106115624304800)) (node (lf 15638241477) (lf 972854491702034444) (lf 15638241477) (lf 15638241477)) (node (lf 17248952545) (lf 13288128568) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 22541129293829) (lf 3522875) (lf 129749620588600) (lf 22541129293829)) (node (lf 57728185999399) (lf 7084252365015470014480) (lf 57728185999399) (lf 57728185999399)) (node (lf 1974417) (lf 8265069181109560524844) (lf 1974417) (lf 1974417)) (node (lf 9298240007368016167084) (lf 129749620613212) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892706443) (lf 3309929) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 864786790262095896) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 7822284280641524072506) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664576213) (lf 127552744914956) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870385950048390) (lf 107213926793240) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227823600260169882) (lf 8855211860285916020764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12839492374438441861204) (lf 16912449656) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224719085) (lf 103365233573926) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 516119) (lf 981891933365026870) (lf 516119) (lf 516119)) (node (lf 1459221259480481796) (lf 100066832859176) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638257831) (lf 81370236551188) (lf 15638257831) (lf 15638257831)) (node (lf 3211529) (lf 134153036005436) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 127557442535506) (lf 1597573)) (node (lf 4362346521) (lf 16107044931) (lf 4362346521) (lf 4362346521)) (node (lf 1035941177349128326) (lf 123156577386536) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 13154115652) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2885902347) (lf 3162443) (lf 945859282015502396) (lf 2885902347)) (node (lf 129205167038635) (lf 116557896908816) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206034056162730178) (lf 117659421818926) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129856946281) (lf 93467615510536) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 3342709) (lf 3422724115) (lf 3422724115)) (node (lf 2007189) (lf 1135009369000722456) (lf 2007189) (lf 2007189)) (node (lf 48934106603545) (lf 117660629778496) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528440393833) (lf 93468420816916) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85232590957988797898440714) (lf 954870333855924252) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021037) (lf 9297996768450533867548) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101272225) (lf 1008926171352268890) (lf 15101272225) (lf 15101272225)) (node (lf 115457138689183988937637950) (lf 107763548586026) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000343173) (lf 3162411) (lf 7748479285549995622450) (lf 10000343173)) (node (lf 1384581) (lf 1080980471888609364) (lf 1384581) (lf 1384581)) (node (lf 8634058124478159274122) (lf 100067101294636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 97862910967858) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887580933094851559428) (lf 3490135) (lf 1098986069003305028) (lf 9887580933094851559428)) (node (lf 1351112876580225036) (lf 10469212184) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 51133264076869) (lf 837769594302578742) (lf 51133264076869) (lf 51133264076869)) (node (lf 1990771) (lf 882780298319167496) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496389) (lf 3539325) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953558569) (lf 1008919572671741976) (lf 35737953558569) (lf 35737953558569)) (node (lf 15034163414) (lf 9298239982621621616704) (lf 15034163414) (lf 15034163414)) (node (lf 8389615707) (lf 801722103706828820) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 878304193461829676) (lf 51131384569877) (lf 51131384569877)) (node (lf 516143) (lf 7822347314543632957468) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 1062924286098661384) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 1098971775352143914) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10134560903) (lf 3309875) (lf 972885277557686328) (lf 10134560903)) (node (lf 127005875314855) (lf 138546787581987) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322920488879339913230) (lf 8265006130714777223212) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177963) (lf 108858027245638) (lf 16175177963) (lf 16175177963))) (node (node (lf 1140973579) (lf 3473761) (lf 1140973579) (lf 1140973579)) (node (lf 11142328850567594852390) (lf 1134999473395925016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704738771141) (lf 954863184614424630) (lf 134704738771141) (lf 134704738771141)) (node (lf 9224480056519836713138) (lf 91268860657676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 878301992559493136) (lf 1237015) (lf 1237015)) (node (lf 94902964506261946789871642) (lf 6862945485923151052828) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1126021967331803290) (lf 131955757547606) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329366109) (lf 909808494763917332) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 846764701413228692) (lf 927848737299611694) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1597507) (lf 1134992876326813724) (lf 1597507) (lf 1597507)) (node (lf 1941733) (lf 747678908379611156) (lf 1941733) (lf 1941733)) (node (lf 3162371) (lf 753720) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740061023700435124228) (lf 3440961) (lf 1099008059235991608) (lf 9740061023700435124228)) (node (lf 15637749927) (lf 6715371526736136437776) (lf 15637749927) (lf 15637749927)) (node (lf 50033618231379) (lf 9298113870836938735660) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449960527) (lf 1099005865245966440) (lf 7449960527) (lf 7449960527))) (node (node (lf 7600842263877932630150) (lf 3260781) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 95665565057048) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151126) (lf 9298023806540972556346) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549861) (lf 846753699786588172) (lf 16980549861) (lf 16980549861))) (node (node (lf 31337759301641) (lf 107215269134360) (lf 31337759301641) (lf 31337759301641)) (node (lf 68723839311931) (lf 8855220867485170778140) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441811996) (lf 8265105228598277226574) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1153060609606975724) (lf 115459861659686) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319063) (lf 13087752250) (lf 1319063) (lf 1319063)) (node (lf 14295801989) (lf 9297978760649094119464) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 12819152934) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 13154091076) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 127557845188696) (lf 1204363)) (node (lf 6510092321) (lf 16912449603) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694914) (lf 927833890268758056) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 14094426194) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3293515) (lf 8560262131081817030716) (lf 11476770955)) (node (lf 129204361715851) (lf 9664659472) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206034056095482002) (lf 138550143057966) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657386792662171752) (lf 9127264264) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 1008911876090232856) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 12885884992) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528305946681) (lf 9932570644) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 1080971123422527516) (lf 14698127515) (lf 14698127515)) (node (lf 16980123837) (lf 8265006121918684200988) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 9298240000213807661152) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 11409260586) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1155205) (lf 3375405) (lf 9002893911361545863218) (lf 1155205)) (node (lf 125355869667460) (lf 1080981571400237142) (lf 125355869667460) (lf 125355869667460)) (node (lf 15906463941) (lf 9297978762848117375020) (lf 15906463941) (lf 15906463941)) (node (lf 9224444023324234301610) (lf 882808887433527356) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720907) (lf 3359067) (lf 1098987168514932806) (lf 86321394720907)) (node (lf 12684992683) (lf 1080949679992307736) (lf 12684992683) (lf 12684992683)) (node (lf 48933972254741) (lf 8265006136212335362102) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255332435) (lf 8707745983091911983112) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182981046451145187346) (lf 3506559) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 66524279136297) (lf 116556286296088) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626072694859) (lf 119860592590926) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980599019) (lf 81370034929684) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663781805736280084) (lf 927848737165393964) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 8265096193911231774748) (lf 1564847) (lf 1564847)) (node (lf 7315726437) (lf 12818939916) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 115460666966066) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355835527) (lf 3506487) (lf 1062960569982206008) (lf 13355835527)) (node (lf 127005875298439) (lf 819734300642705424) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893165199) (lf 113261241024556) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091621) (lf 972888576562495562) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301723147) (lf 3162467) (lf 5301723147) (lf 5301723147)) (node (lf 131403384971431) (lf 864785690750451736) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098997070630109380) (lf 9298140897932261146678) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727597867093) (lf 9395699724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838675991) (lf 954870333050617872) (lf 5838675991) (lf 5838675991)) (node (lf 103916399583387) (lf 756690507358601244) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332555816989) (lf 131956025983066) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 972858889547218964) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 1008913530592428078) (lf 270363) (lf 270363)) (node (lf 680003) (lf 8264916056523206393896) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 801722103908155412) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 107764756545596) (lf 3227907) (lf 3227907)))) (node (node (node (lf 756683911430455428) (lf 3547567) (lf 882808887232200764) (lf 756683911430455428)) (node (lf 1400875) (lf 756683910288834576) (lf 1400875) (lf 1400875)) (node (lf 102157552558725185994768402) (lf 9298140892434703007788) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 110620845065368920025317422) (lf 7969624018563054534664) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1224996691971784716) (lf 3285391) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 16308986035) (lf 12214255640) (lf 16308986035) (lf 16308986035)) (node (lf 119311441748119) (lf 12483231802) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147507) (lf 1044912086343680012) (lf 8121147507) (lf 8121147507))) (node (node (lf 48932092846101) (lf 117660831105048) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738221912093) (lf 8043600157037493141532) (lf 35738221912093) (lf 35738221912093)) (node (lf 778319) (lf 1008919574282502222) (lf 778319) (lf 778319)) (node (lf 1139548161054703804) (lf 129753513033766) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1269903) (lf 1008913531397734458) (lf 1269903) (lf 1269903)) (node (lf 47834057990151) (lf 837761897721184296) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 12819185706) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375377) (lf 118760544075846) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155655) (lf 3522833) (lf 118760812511306) (lf 155655)) (node (lf 8191210140627507527822) (lf 107215269593152) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 8855301938875533361192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860044900) (lf 945860936517435434) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 92368641532036) (lf 3293509) (lf 891816086486958140) (lf 92368641532036)) (node (lf 58827831894059) (lf 7084369458605781860368) (lf 58827831894059) (lf 58827831894059)) (node (lf 118211795902611) (lf 1135001672419835948) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040943823) (lf 6936642379230459625480) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 3506545) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443220147) (lf 1135007169977434136) (lf 16443220147) (lf 16443220147)) (node (lf 9076798002144061571270) (lf 8265105217603160948794) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 7969840193544191967244) (lf 7986667575) (lf 7986667575))) (node (node (lf 84628054252200188107194376) (lf 138551552344088) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106115557187757) (lf 7084387479601361141788) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 9298167936022699835476) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 8560136018197622521894) (lf 1007735) (lf 1007735)))) (node (node (node (lf 872488965) (lf 3522847) (lf 16375513180) (lf 872488965)) (node (lf 15100813457) (lf 1008919579315667022) (lf 15100813457) (lf 15100813457)) (node (lf 14698537163) (lf 9298167911833444024360) (lf 14698537163) (lf 14698537163)) (node (lf 8255266859) (lf 778332) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624369291) (lf 3227987) (lf 8707908141265799938108) (lf 13624369291)) (node (lf 1053944578930204810) (lf 8265105194513416765456) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 48933972369429) (lf 963865985822670894) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194349) (lf 115457848393736) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 14227767320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691792317210438565912) (lf 954868682172563520) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 113643749955258445950812216) (lf 115458653700116) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698373275) (lf 11274838056) (lf 14698373275) (lf 14698373275)) (node (lf 16980091053) (lf 116558702215196) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 860280996443275272) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 882798990016839722) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1105927) (lf 3457327) (lf 882808885621522488) (lf 1105927)) (node (lf 88859811120685952419553314) (lf 119859854639194) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1941645) (lf 8264979109117012951084) (lf 1941645) (lf 1941645)) (node (lf 68727060930605) (lf 909834883244310596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95118293082253) (lf 3277149) (lf 9002984000946279481426) (lf 95118293082253)) (node (lf 12684992653) (lf 819747494782369816) (lf 12684992653) (lf 12684992653)) (node (lf 64327135043605) (lf 117659958689846) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 8707836055084459556872) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108525670547) (lf 119859854393379) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524279021593) (lf 1080987063388209176) (lf 66524279021593) (lf 66524279021593)) (node (lf 138003407855819) (lf 117661971955796) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846250203) (lf 7748479269057321205780) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914386186381) (lf 1080971124496269356) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 8265123215508996046876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 891789698409218060) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 134152364916786) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3440955) (lf 1044953867785797688) (lf 1122313)) (node (lf 1035927981531652230) (lf 6198808649475800924176) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101190289) (lf 11543707692) (lf 15101190289) (lf 15101190289)) (node (lf 139104127590573) (lf 1062964968028889170) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745239183) (lf 3342691) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260750) (lf 1135001672419213336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1098997070629994644) (lf 1135007169977974838) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 13724918087124272316500) (lf 115458116829196) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282159239) (lf 107212048367632) (lf 12282159239) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 7822194192156302082076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767837) (lf 138553498501216) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067245805) (lf 9003074038853966594068) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221199) (lf 13087719478) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 783718702192640040) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 909808494965243924) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 12617220156) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 134153975529546) (lf 1106053)) (node (lf 4362346525) (lf 14631329882) (lf 4362346525) (lf 4362346525)) (node (lf 127008023044231) (lf 116559507521576) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789388457) (lf 1564728) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5033271307) (lf 3260743) (lf 8560199080687033729084) (lf 5033271307)) (node (lf 96218878664843) (lf 105562780467216) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361377491) (lf 864786794020339758) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040714415) (lf 91268592222216) (lf 16040714415) (lf 16040714415))) (node (node (lf 720655664502898824) (lf 3228021) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1548437) (lf 1008908577555300376) (lf 1548437) (lf 1548437)) (node (lf 9076798001593970114710) (lf 1135009369001230394) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 8707836057283482812428) (lf 16577781943) (lf 16577781943))) (node (node (lf 6107144219) (lf 878304192388087836) (lf 6107144219) (lf 6107144219)) (node (lf 12685107357) (lf 8264979100320919928860) (lf 12685107357) (lf 12685107357)) (node (lf 12987084341976450695200) (lf 9298167937122211463254) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 974943) (lf 97867943788586) (lf 974943) (lf 974943)))) (node (node (node (lf 4630618117) (lf 3260711) (lf 846774590507515954) (lf 4630618117)) (node (lf 417827) (lf 963886881576763476) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 7822203208151649861676) (lf 14698504331) (lf 14698504331)) (node (lf 15906726091) (lf 15838576735) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559947) (lf 3359063) (lf 8560262135479863541828) (lf 15944059559947)) (node (lf 59927477723179) (lf 819740897712504856) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 102266795671606) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248952557) (lf 129751499767816) (lf 17248952557) (lf 17248952557))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 16107044888) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123159866687700) (lf 8855446067257749012544) (lf 123159866687700) (lf 123159866687700)) (node (lf 2056315) (lf 129752305074196) (lf 2056315) (lf 2056315))) (node (node (lf 51129505521677) (lf 819749693805658147) (lf 51129505521677) (lf 51129505521677)) (node (lf 532543) (lf 131951865233436) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 909801897895477256) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 9002893906963499352106) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 1062952873400696888) (lf 2617368583)) (node (lf 96218610196615) (lf 1135030264486920288) (lf 96218610196615) (lf 96218610196615)) (node (lf 61028197556295) (lf 105564659515436) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944845590572) (lf 1044942878508122180) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11611119757) (lf 3375457) (lf 9003056061838852423768) (lf 11611119757)) (node (lf 1433647) (lf 1008898681950502936) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 138550679928886) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315731) (lf 666609714423037964) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295474325) (lf 878287698908119056) (lf 14295474325) (lf 14295474325)) (node (lf 32439015923739) (lf 1135039055815114776) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331868874) (lf 14228062292) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2072701) (lf 7969876226739257507860) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 878301994572759086) (lf 103914386137229) (lf 103914386137229)) (node (lf 140750441922748) (lf 1008892086491807772) (lf 140750441922748) (lf 140750441922748)) (node (lf 1908965) (lf 76972190040076) (lf 1908965) (lf 1908965)) (node (lf 17248952513) (lf 13556596792) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 22541666164741) (lf 3350935) (lf 134148203970616) (lf 22541666164741)) (node (lf 57727112241161) (lf 85771570872336) (lf 57727112241161) (lf 57727112241161)) (node (lf 16175079569) (lf 8265096202707324796972) (lf 16175079569) (lf 16175079569)) (node (lf 1957999) (lf 134148203970623) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 3342697) (lf 11745222791) (lf 11745222791)) (node (lf 63225878470707) (lf 11677319192) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426781003847) (lf 8265006138411358617658) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549875) (lf 129751768203276) (lf 16980549875) (lf 16980549875))) (node (node (lf 13745439023113) (lf 107214061027352) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548349) (lf 774704905868115996) (lf 1548349) (lf 1548349)) (node (lf 12839366271999406669852) (lf 8043735292514105196622) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224719037) (lf 107763280150566) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 778263) (lf 1008913531129298998) (lf 778263) (lf 778263)) (node (lf 11953940565910645915652) (lf 8264961092519480180776) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 1044940126843371540) (lf 16040911047) (lf 16040911047)) (node (lf 3260681) (lf 111063828348996) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3244315) (lf 129756465823826) (lf 1138823)) (node (lf 6509830169) (lf 16107724912) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575395639430) (lf 131952670539816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108541542568) (lf 13289119814) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5033517067) (lf 3195211) (lf 8560235109484052758588) (lf 5033517067)) (node (lf 129204227498123) (lf 119856431841296) (lf 129204227498123) (lf 129204227498123)) (node (lf 8043744303020015894674) (lf 123156980039726) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926084186217) (lf 765686707202113544) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (node (lf 134153036513428) (lf 12885426200) (lf 134153036513428) (lf 134153036513428)) (node (lf 66526963769431) (lf 119859653066816) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295513) (lf 6936741465019331723284) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537361555) (lf 963877533110681628) (lf 10537361555) (lf 10537361555)) (node (lf 139100906021021) (lf 105563585773596) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564909216) (lf 9298167939321234718810) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2105595) (lf 111062083518506) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1122437) (lf 3244331) (lf 7969840214434912895026) (lf 1122437)) (node (lf 1876137) (lf 116561319755860) (lf 1876137) (lf 1876137)) (node (lf 1663173) (lf 7822239236948668891180) (lf 1663173) (lf 1663173)) (node (lf 16846250187) (lf 1044940128856637490) (lf 16846250187) (lf 16846250187))) (node (node (lf 9887652990688889487364) (lf 3211609) (lf 9002956972751445442630) (lf 9887652990688889487364)) (node (lf 1351139265865949226) (lf 954848888546885656) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 64327672078421) (lf 9297996782744185028662) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255348851) (lf 74772965163016) (lf 8255348851) (lf 8255348851))) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558553) (lf 113257751363608) (lf 35737953558553) (lf 35737953558553)) (node (lf 15034163412) (lf 1135012667536113728) (lf 15034163412) (lf 15034163412)) (node (lf 8389615675) (lf 9002812830075578630164) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 11543085091) (lf 51131384569869) (lf 51131384569869)) (node (lf 1581247) (lf 8265069172313467502620) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 666609717040283660) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 11945836594) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208302727) (lf 3326259) (lf 107758314094648) (lf 11208302727)) (node (lf 127004935774343) (lf 138551552344184) (lf 127004935774343) (lf 127004935774343)) (node (lf 13893198023) (lf 8855301941074556616748) (lf 13893198023) (lf 13893198023)) (node (lf 16980484331) (lf 1044943978019749958) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973575) (lf 3490145) (lf 1140973575) (lf 1140973575)) (node (lf 11142328850567594852366) (lf 783720896249823256) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 119311307415701) (lf 9298113876334496874550) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007157) (lf 7969741114352389636108) (lf 2007157) (lf 2007157))) (node (node (lf 1677910035) (lf 878304191582781456) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550665754) (lf 7084306414808068325404) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956382669815962) (lf 14362280022) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 7969939277134040809492) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 846764701413228684) (lf 954870335063883822) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 565315) (lf 6862963506918730334248) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 860280997248581652) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 15570108472) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740061028098481635332) (lf 3473729) (lf 7305793462074738245692) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 92368640737296) (lf 128104447402121) (lf 128104447402121)) (node (lf 63228026216531) (lf 8265105209906579554348) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449927759) (lf 5460866824533992112136) (lf 7449927759) (lf 7449927759))) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1135002771930857496) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215052822) (lf 116560715481146) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980549845) (lf 882782497342423052) (lf 16980549845) (lf 16980549845))) (node (node (lf 48929945346057) (lf 1597464) (lf 48929945346057) (lf 48929945346057)) (node (lf 33539064438813) (lf 783712105122873372) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 9298122896727891165262) (lf 794719) (lf 794719)) (node (lf 9445872513900345131196) (lf 118758396592166) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319055) (lf 927848738104918074) (lf 1319055) (lf 1319055)) (node (lf 15369543813) (lf 7084387486198430908456) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 882796792805621798) (lf 15503777959) (lf 15503777959)) (node (lf 3260685) (lf 127556503011396) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597579) (lf 3522845) (lf 129756868477016) (lf 1597579)) (node (lf 10805813393) (lf 16913031292) (lf 10805813393) (lf 10805813393)) (node (lf 12175256455500754599946) (lf 8265096200508301541416) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449976939) (lf 14496235583) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3359055) (lf 9002983988851651575868) (lf 13624254603)) (node (lf 129205167022219) (lf 138548129792016) (lf 129205167022219) (lf 129205167022219)) (node (lf 1744981) (lf 9298086850338686091310) (lf 1744981) (lf 1744981)) (node (lf 1657395039200723052) (lf 103363220307976) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10403094675) (lf 3473785) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 1080969471201902616) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332377) (lf 138551351017536) (lf 53332287332377) (lf 53332287332377)) (node (lf 70926621024313) (lf 103364025614356) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12550627475) (lf 107212853674012) (lf 12550627475) (lf 12550627475)) (node (lf 106115557073053) (lf 8855301932278463594524) (lf 106115557073053) (lf 106115557073053)) (node (lf 827427) (lf 1135030259722158176) (lf 827427) (lf 827427)) (node (lf 2105535) (lf 127554758180906) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 9002956961756329164850) (lf 13221601413)) (node (lf 1368103) (lf 117660831383638) (lf 1368103) (lf 1368103)) (node (lf 13624713357) (lf 7084387488397454164012) (lf 13624713357) (lf 13624713357)) (node (lf 1941613) (lf 909830485197799484) (lf 1941613) (lf 1941613))) (node (node (lf 9731940491) (lf 3391835) (lf 9002956974950468698186) (lf 9731940491)) (node (lf 11611234445) (lf 85769960259608) (lf 11611234445) (lf 11611234445)) (node (lf 64327403610133) (lf 8855301946572114755638) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255332403) (lf 891787499184635912) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182981044251920580612) (lf 3539327) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279136281) (lf 1135023662652096536) (lf 66524279136281) (lf 66524279136281)) (node (lf 50033349713947) (lf 123159127523406) (lf 50033349713947) (lf 50033349713947)) (node (lf 16980599003) (lf 1044916484390191124) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280076) (lf 954870334929666092) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 8855392004271011168284) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 9396019212) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 118759201898546) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11208417415) (lf 3522871) (lf 1098989367538040888) (lf 11208417415)) (node (lf 819750800968704134) (lf 864770297587499024) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8781650092016033906830) (lf 116559775957036) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177957) (lf 111057050501194) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301723143) (lf 3195235) (lf 5301723143) (lf 5301723143)) (node (lf 131403384971407) (lf 11543085080) (lf 131403384971407) (lf 131403384971407)) (node (lf 972894631594852500) (lf 8855446061760190873654) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 66528306045013) (lf 103363488743436) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 3691175955) (lf 963877532305375248) (lf 3691175955) (lf 3691175955)) (node (lf 138001394393259) (lf 9297915703657241051164) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 14630715482) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 8560262109091584475156) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270359) (lf 1080971124630487086) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 774711502937882664) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 846758098034458644) (lf 7449944167) (lf 7449944167)) (node (lf 3260675) (lf 108864268189756) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79174032212100) (lf 3178821) (lf 8707746011679214305340) (lf 79174032212100)) (node (lf 32438747504683) (lf 94567664025616) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438002440724053245970) (lf 8855446056262632734764) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194347) (lf 630578720796672008) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224996691971784712) (lf 3375473) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 133603213598867) (lf 927841584031383576) (lf 133603213598867) (lf 133603213598867)) (node (lf 135804250415303) (lf 138550948364346) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147479) (lf 1062926485121597452) (lf 8121147479) (lf 8121147479))) (node (node (lf 48932092846089) (lf 119859854393368) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723839311917) (lf 8264961085922410414108) (lf 68723839311917) (lf 68723839311917)) (node (lf 1843423) (lf 9298167932724164952142) (lf 1843423) (lf 1843423)) (node (lf 1153060609204256956) (lf 134151559610406) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1564827) (lf 1080971125435793466) (lf 1564827) (lf 1564827)) (node (lf 12027736550504854511682) (lf 9297996775047603634216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129454243881) (lf 11409285162) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408145) (lf 13288308806) (lf 3408145) (lf 3408145)))))))
set_option maxRecDepth 524288 in
private def p33053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44be1dd912ea41f060c906c8d310272474409520b80620fba904c141240f46241f748b591b222d242dc91d10b548167ec87571fb5480e34286b2a40301c474e51ff80e23a7a8fec6e707de47ee4438912a3f304548ed51f7901e244a8fac6530cba16ea170c7af05c2081a20cc0630bee10628f9c7410e760c028f7c0ef01d6008a1f7c3d707dd42ae00a85ad04793d5e2bb87c50b193d3e7958fe703623baa252cf4f094a12fc25d8f4c9e9f3d5c25984af1e9d3d5e7ab84c7215546e68f791b915920cdc5f651b9868246e28f8c73f0ef147be58b8cb90676300224cc3e50931471601b91c523db169c11e51eb8bda45c48f4c00f04c922fe1078373116306340de41df8f7a15ec8f18475117a22fc49c892d119e22c438181df09e9479e3de851d0ace477c8f2c21111b606f440fc87d103d475610e91d4a3c7064c39c84750a853e0e3a083668b2315dc2c843f980720fe2789c5ed0c2d3b5e7898f8303623b5a33fc6810cfe16ea8f0c8d31237247448d51df8aee08442b3858ca1d717b430950b58bb643aa7b2cf65216a12c486451dd8f321e843ba51db87ae00c409f918907dd12663698498a3b30f941ef84e2a3af47045d08b9306e22dba782cffb1e6212c480c4499825a1262551cc21167a01c45514f03966201c454e4b1396422c4c1b88ae49da33c1476884b11e0547562bb87c50b1a455c1e451d387c618ec2dd51c1a38231641b98c4aa3a300f4165823ca39f16cc00d826486d30ee41b451cd806e015c03e51cb8246126a8e4c015003601f28e3c30100460a640d1836aa38b015c13251c38bea17c43d742f1845e0bc28e0c37706fa33ca8dfc3e5024612628dec74106d146ee1f28498a3732bf419a8b16a36f1784026860b00ee46d647687f1919a1fc28d9c33102ce020a8d8c3e10bd61052888c5ed04c1210e8888842a35f036416c436b87720daa8d6c3b90e820daa8d5c19b03ad46a631d80a9054d0ba61de82e8a34f0edc11083cc9db33b6476f82af1ddd46962e0860aa3470b948d0c68d0d1216ea1f5c3d707d5467e28d85191ac9467655f8a6501662b9277ccef902fe05ec7674ef99df205e476943d38fa20f4a8cdc5c107dd46661978266a32f116421a51959e3a3a740bd8fd2a3271ed43b050ff87b618a487f918ea32300bc1f8518f845a025c14543f18b8a0fc2443c8cd110d203e466880ea31b0d1c373518b87ae06cc895914d23132224408c86f102143ae022823c906f16bc2d8874c905b17dc87548038b9217b48b047038a3a16320afc21b0f8215dc33983b501b20d2c46788d5127224144108843126e200c481918505b203f407f869f0d4209f42f1804b011a009c31285bd051620ec41b88cd122e1f8c470882d001a1694125815f0e0607c43ca81890e5e0daa8c3c7d104520f428c2c673076a036416b43a38746460e3e583d0a30319cc323869ea2ff1ee41e3517d8aee1f042c7517b844a0f428bcc3d70b8a0fb2884c5c3221145de0bd84bf027d2136492884ca2eb04b424e432587660c928b9c7ed110145c62e7823ca2ab0ebc8aa516f80560fb28b6c5cf22d70afc8b4c03d0479459e43891659272210a8b1c8d1103324b440c51618e7a1cec2dd515f876e0f4a8aec73f0ef515160c78544a2b719cc35051598aee08748aa858f22af21e446bc8d911ad455610e83caa2a700ec08e8022a2a31ce40c98356a29f0ee43a4867f0f5d165e2bf859683b7039c112810e83b307640f981daa27f169489f864ea29b131c08a8140a29717940288404a29302942d985af0552067c01147ed924e1fb28a3c7c70ee945163aa864ea2871f5c43f51418b5a169c20a513f91e2249446e513d8c46192a406c1ab02811f8644287e1101a050289dc0d1038a0724103513986ba081a89bc3ed226b193c479c883039b245c4794107839a041c068512d8eae1ba241ad12d106944ce478864aa2631f8448886e8a25f1c440b5832e912b2254896c92510fd44ae2e38031098e0fc2894c4b3022e0502893c71102d6142a892c21103e216344108939119d448e47e880ca243225449287f4817706cc05d511f902a2364490511d83ee07d417487a70661446e34282e88ca31cfc2a94087813a0342042c087001e0212326c6510b36193288cc6230c9d445e3a48366823b047c08e8206a22b2134492890a85cf0ef4173477f8b0a1a3c22f477d8efa1e5c3bf483380c2008a3f4c7e91065444e4188891919a2242888c93911fd443e485888b924a22523ebc7d7111544364928834a217223444b51098eae193a883c8e91216440a454c7e1115144162f0840291d7182c3edc7db11d5440e30585a10dc1214e3f08852911b1f6c44651019132245c45350ff88421f9441d50fd912a2494478489d8f6a1a82415c92710550b8e1de82e28fcb1f9444e50fb8f761c9a87cc4d721ed20a6492882890c320a44928860a1ef0f7c1fc485190a2245c41b50f58bc6182a879c8d521e3241440150ef82ca05a401150ed82ce058c01143d1876e0f42875c06304c943a6431893912510f261d783c8a1cf01e403d8022a0c30b6c1505053a0c2128425a9052a0c341542549060a1cb07d40fd81d6a1c71e743cd83e107c6117a870c5bf0e361b8286fc1f703fa075a86ec05b00be081a86dc4a3096a3d6286cc3d7097a0faa86bc2b3055e3b6286ac21d078d) (ReplayFast.packedGroup 6 0x19cc8ad891d04de03fa955d2730f460daa954c18d254f1cdc1ac52a58c620a8a951c5d721ed4a863dc83c90ec64a7e47d8872a53b080c88d529b84fe0d6294cc73f252f06749315235a46a1a7a94ac63f08954a4e2c8920d03090536066814d03a54a46059928aa4e31f0c938528f85c60ba434482a6a51b43cc2c8528b81b209fc07e9185251345943fe5287878e4a1640a8184a50743b4198528181c21152927c569249d49fe3a58556a4fb04dc0c1524f842202cc909924f11aa079c87880fc8e0b058427b46798e6e06341d885690f6e08442bb88cf11a2218c40c88fb06b20d5c0de81bf0ec61d8488e808d0c4a1aec08a864b11e24434426882705120bc4382867911c149163389244a4f7036493cc3c924ae03f217fc745033e0bfc1b652778ce649c293ac0e724e70a341735271a4b648e434f526f834e1552936c81f126949ae0c9873906b1487e90f80fca437486c2c752698bda098a933c15d030949960ce8554a4c7109c2aa524f8422493a930c42b015548ce39b89390ce609fc47f916510c648cc16b525f884e49760d3874b0aa91a8e09b81bc8d3b1a8c3c1869ca4b7083c92cc7c30791495e4028878a4ab039c17352538f8a0f22928c1b31e59493e909924da2c606fa925c8d7109149263e283c9248f455c2c7524581b6114a921c671246a1a82920c5cb0c2d48fe47e86a0a47b06340df523b879248e643d8908a46f3f4c25d8fcaa46b48ac2c84815902a21e2919c1e706b148c60c7873508ea150a917c6710d4148b62c7922b91ae241a914c68505cd489e34782e6a44b19ec16c52238b9a17ac30b5221894a3c12403c0ff100e1a8290fd0f1103548764548884a4371d8c90cc8fb11a1485e87980fea42b23ec3b151fd876e0f4a8f5c8871045478e47088cea3671f9c46751af8442457a8d1c05300aa081a8cdc7e31045184e2e48612a32f07c4471518b81fa1a7c403c807121101f601980d1002e01f28c0c5c723f945fe2e490eaa2ef1cd42a2516f81b603fa8acc7b7229b15a42c65145895e3c8289dce791d5e0ac474a513791fa1a7a892c86d11b544763b085c30ec5057e1dc815e85c30ef41705107807644ea882c3e3232d440e2bb9124a1ff0f5c89b50d98b7e440a0efc6ff03bd43561dd91b2927f0ef48d1493d8b7e441a49dc02922ed1c0e3de870292731ed48c040bb805a02ea49bc5c3228924b61d79158925715e48f149278056466a492c09721fd24761da91ae922f0ebc8bf43f187ae0fc2488c3d722dd2416018918a8a8b15e42a2490383f2447246cc3d92209041e0198106919b00c48a643cb875e0f2a16bc3b505ad0a2e116828a851308b4144442587b610922c7c5770b1d0ffe1ec83fe880b0f64202432787660c9a125c22b0495091e1158246849308ac12442d9876a0b62210c3db08410c8e1d9832285ab0ed416a42f3845e0bca460c3af21a90f1e1d783c6878b0ebc1e243c3875e0f0a1f6c3d707d921f601890d887d30f5c1f4447f87ba11fa200c3d90801100e1ec8402880f0f64203447b87ba11ea23ec3dd08f9114e2be8452902f21f440b487b90fa21ea436c87d10d9217e43e885e909721f4425480790fa201a0f8c8d903e1207646c881c91472364451486f91b22302402c8d91009205646c8814801b21bc00647fb90de1fea3f9c86f0fe5215e43788568fc723343f148c9919a23223fcc8cd0ff122ae46688aa91fb241448148a1920a2282423c905108d210648288409167247445948fb925a24aa432c92d10c920fe496883e91c324e447047e792721f9a45ec939117922be49c88ae913f24e444f48639272218a42cc93910b1239e47e8910918f23f446348b991fa22e20cac9170329231648b88c49133245c44c467d924e19f245bc927116d209e49288268fab24943ea48a5924a22923cac93f0f29239649d879491c724f43ca48e1926e1e5233ec8fb0cf9169647185a491bf23842d248dd91be1692413c8dd0b49209647385a4904723942d241f1904a07c2410c82303e1205e41381f08fcf20840f84195902e0652006c7e700191f8e3f1800c8fbf1f7c00647dd8fba00323ecc7d900191f563ea800c86ab0ec41aa435787620d5a1acc3b106b1150e2bc854289eb15ec27a44f38af613ca27bc57b09ed11562be8454883f0f6c20f442387b6108a20ec3db083912061ee84808b1b15dc2c645898aee16222c5c5770b15436e25e90da9eaf08747ab51c584e647127c1c27523d519461dc8f8287f30f7c1fc45818b0219428e6c27323990f4e11483d2a37b0ee48de51cb87ca472a909c21b22f945563e29154a31f18a48c751758da645d2895c3d7225548461118596a28301648a05151876245428a5c3d92295446e1de911aa22f173487c45858772445a172c3bd05c90bae1de82ea88bf161422f454f8b02153a21ac3e308690cb61dd832c86630eec198433387760cca24ac3e509290db61dc836c86cf0ee41b3436587720d92830c0a120c112761f2849c892f0f9424b441787c2105a287c5830a1d14362c1850c8a17160c285432b87760caa197c3bb065d10561f0841488230f84208441387c2104a24dc3e50935141e2c185068a13160c28443cf876e0f3a1e6c3b70799155e2c085568aa716042a945518b0215422aac5810aa910661f08418a3a317548e843a384420e8a893c583224d)) (q (ReplayFast.packedGroup 6 0xf3255bc64718cd0aee11291c5013a0aec1e6838507320a9c2d4916a8d33234c46a891b11fa1cac3c6869890bf217c46d479d8a4614646c843d3a1da008c17b832e857747149b080e7044a0edc991915f07a60f343d887990f2e1e6c3ce87cf07360e141cc82e9047e09441278b6f156e031404e82a70b6e207415d821708ca0dbc056802318f611149bd84150622139429b8507161a148c2c888d310b64e3c66b8cdd19b232dc2ac81de961b4dc45ea8b851b31207604e91528577031410b809d054e16dc1b7827d015a008c63d844526f60c4427282bb0a46164446988cf11a2216c431881911f64e3c5c08b7d16c10aee10b881d26e21644468883f0576191c6b44ab796de471404e8225079a0e641c280e722be1e6c174824f07360dbc3ce879704fa02b49b083b7046a2adc63d8abf161a2d4255bc09d07320e1415385b707360dbc13e80ad076e08d4188830f004631ec222937b272613945868ab715721b742ac8f6496df471404e822522be0f341cc80e70f360ba41c2824f0f3a1e5c1db8b6f018a31ea926c701067e1c92918ceb902f63d0263dc2a70b6e008c9bd939096df08948af83cd076e0f4c8e28d65013a1f3c1cd839901ce1e6c1748251070a0a9c23285b7049e0dbc3ce87990f624c8c13e80ad26c22dbc06284450046105408e937b0622139463d8cf91ace14dc954850710d621a4420886f0576191c6c98d851b1a48c4658c5630ac2361a63dcbd116fe2f345e38b8f177a191c1d9870103261b742bc873906b2218c432892911ca1d7c3388d7e96df311c6418c7f16d630e463c83b10e724aa4380857910ca2394338846518d920766258b6f103a31ea5c2c211031e1574926858c970315a495481bf031e32c25becb8516fa4d645c04b0d842215a495888cf11a2218c40c92a9037e063c5865393968a2b0458a881d842220728e2c0e7044a076c5b8932322be0f343cd8399238a0ba29c0c33f27014e3e19f832782b61c04193536fa6de41c438e90d2a6df1c643909074a33f2cb48cf8d529da74dbc5984c7d836a06dc7694b7183b64db40738225271d2da65b48c7d0aba2dc25b4c55b0ad22da29c8d1a90aae02940d082a70b6e008a917c605245d4e3e3cd82e900ae4d9c9bc808300220f341c2839923520a9c318844aa71b05ac2875293842e4a4a9c5c55b15814e2639a921aa70f085c0c25385a70a355c2918b28a70b145c28c8b30a7071bfc393538182b64da29bfc39b234d4df60cb81d0a6f704ac0938206a6f300e404153778906141a9bac14f03a14dce0eb91ab03320a9a9b8c51f1a9d4dbe28e8b26a6db08948af536b8022005c04153698f7a085c2919292a6cf0b9c3cd915ea6cb08949b1c7cf22bd4d861ce92e2a6bf0ee40cd8206a6bb066c1b5535b833a10b42aa4147829a051c01153598f82191c39a855b0ec54d5e12682eaa4c303b493041cb839604729aac35926a20f229a9c35926a32194439534f813a494a984d30907d9494e31882a4907b459c16b4783843a494a15cc27f06e20ae441e884122ca21dc16b878307914d3610c91850f8649be8b28871079523fe99381a724de0daa40ec18d0e7215741ac881d037d186e47088fe8c3318642d3861aa697036c1069349a562483687980fc8ffb483407e4173843615dc07f87fd21e21f9c46a81730b214d1e241850aa36715dc28c815d236616429a2c04b04954d0e24584dea65f1a3c9975341903a06f299fc03500fd228622988a111a90e4e06783932355051e0cb814703a54ce62b2821726714cf60b5850ca67723ec42253398a3e48662c692190ec14cde24e84e4a4371edc90d5335a3de0ba2999c3e507c61542998c7a305d14cbe07982e8a65b09fc8c2932106b14cae0cd81d4a65307ac07f5327885e06942aa53258166462a991d15f0f321e6c98b481d903a21aa990c86510894c7e9368760a63b00ec068531b851e0b9a98ac24d05ca0b8c3d39314a633115422985e1258a108a98bc24d05d24c561018330a627120c89353118bee018c20b5273870e49ca913c0f3244d4c3e3fd8888a61b0a2c025930b8fc620ea984c60b260f1f6c440530580ce4c0e11f85fb04f54c063d2877aa50b4a141e542958e920a541b552d587724b5297fc0352346008a97ed2190b194bee1be92eea5f3204c43a83caa4c71cfc93152f7903206fa97ad16505a94bce26d90f6a4930874924526f854a0a8431d926e89e714640ae859109e622cc46952f1826e06ea977c3c9037e4bb640e8878a557036c07e5273a4e60a341e881f303ee4aaa457c8af119e1642975c7cf22f54ba60cb819921cd4b9e0ac815705e2214c3ef52a7831a4a9a972c1970332008a953c37b254d4b8e1129182a5c306740eb520da1e2208247fc8ff0d3d061e2c8920d030d4b3633980d9119e23548b290f111fa461496680fca5bf1e643d0877aa5bb193c96dc7fb11f14b663e487410ef54b5e38487aea5ab1d141b486cd8d9a1eba969c22125a31f3c1e852cf8cf60b5a966c2b10d3d4b2e3cd82e8a59321e4963c8d70b214b163f28822a58700bc05c52c180b201fa95fc63905514af63a4836aa577120c2a987a10a154ae606c867323154ade1c087b907914ad610692b10cf30dec33c52b381b203f2958c569255f1edc2c75273851a1e5c3cd836b03fa49ca956c8d511fa43c4467916501b2) (ReplayFast.packedGroup 6 0x448e054863b086913c6891888507d513be01894212255114627884ef08a2113c8cb40df802e034206ec0dd01be1f52a2dd29f0ebd516609f91f7a3ee1ba2a2bc32f06620be45a1c2550b752ae655c9457168615a45a254578aba158c5a55421a8422222967c0e1259d5156a23858ea8a719843595451a31204eaa27c527116f22dc440483d81c219ec41e544d822e1ae48cd544b8f8619c410c923fa47e0f2aa24c7c12426511e91586a0a47f48fc43b544580ae020a9e5d3cb11d9506e35d811507de21fc4448885109a2044a0d517587ca45d2a21c05908251d963db8764a8831f249084bbb9782156c5dd543f8e96069c1b5543d87020dec584543b8c464fd62e293f48d7f1afc39b82f28e0715dc2b286dd0e064784393538b872246f255ccab927162aeaa1cc4cf07f150de2ca810d08e118269838608a86b168c24046bd8d7a1b041ab5433a2461fdaa18d411115722ac42a542f836244a2a16c73f0a9d50ae04780b681170f7408c808b0fa950a60ce8556a84b023ca1254278bc2013420154258c461082896d12d0362244c4079128a847178c9a25421902204faa0fc6f50eed4e36388938ca83b0a4c0d18364a837239c17988cd28330dec37454178f7e0f1ca0ad4090e4d504e95b87e710e14bbe10792eea823046c3608480a7c34f84471540f82f601daa06c00905e5502e312864ea81321ec491540791da221c1f4482585e6215c4125405842a0f2a9ffc7bf276f1c9c491887b07954e7e3df83ca989b0e04626404f84560244027800ca38316a4704c5b50df5381e29d8480958f05e45634e038b420bc2700d39f11ee193a6d3d3ff0606369c1849405278e384c6ec8e1d1c2244b49cf89129b4f0c2c7188e131b4e38b26ebc2bf277d369ea028dbd1bde4f1c1dc83b723a20b2c1848303276e375c7038e011c0600c42638117280e44a409f81791b4e09e4704871b2381501e891888522554ede7078e11059647441eb83b9076e376470e8031098e1ae408b93b704f238a438d91c10dce47dc0a053b79bb236cc11583bb077a36a40258179027e4f0440493b70faa2b641408ae8a80b4ffc2e38e12a7ff0c2c71853f587de23cc32553dd896238729cfc8872255395e2e48e56a25b12cc35c912ca2231c6c3734e3b89620fba70bc625126d37d6047853b084536ce6fa939f1b6644446d98e17005638ec6fa51119b52009c6de4e17888a384a6d9d3fd1b6644449ff8e291c5a37d49cf826927ea23b43f88e171c2636a470780450bb6013403b817902fe376487c8e209c2f37d49ee8e16a7eb37d413493dd1c2601142ed8e170bc216f43058e0f0e421c6c71093f51c61500e2f08608a803015c99f53ff9b66110c709510ba21610829fec3bb076e4fee8dc8e0e9b6737d49cf8da927fe4ff49fd93ff1bea0f9c8888db3122222043ed93dd1c2e37649d58e0f0e360c5471853ffa22238a29fdd11127f636a471493fd84e2383a9fdcda91bea0f9c8888db327ba244444487f327f6013470b53fb80ee05e470751119bea0eec1de827522214fe636391baa7ef172c9fac4d521ed47b665c833f1a3939d68b983ee9ce300ac1f7917300e9395e3568610911f44c44474e4f84e200ac44488810fe61f6c03b833f2349390e19f8345186538de1dd83bd04be003c71b4e3ba73e36a271bc3bb077a47b41304db3a7ea393c2e28e711b6638246f7c2c1277536ce9fa8e4f0b8e39d49ee8e57273e36cc015859d1c7636cc1dc83bb076e0c2c18883151c6e390c6f7834d02f204545848af905e60cd442a87f127dd4fd62e08e12a73f09cc9cf53f382ba4e0c88fd11f03054fc647386e6a3f3131c8fc53ef809a01da9f6c09d05514fae04680b6a7d30ee41de93e78c7602a415452c78c52108242ed2c710b94f362df93cca7cb22a444753e38b7e1c648db53e18afa03840f847d9911a1f629efca5d0672297a9e6c6bb27994f761dd83bd27b717dc0318266a7b34bb40de53d782fe01da9eac5e107fd4f4e27c8059082d4f4604b862908454f3e04780b8a79b1c6425f86e6a797221c1f653c98d8e1bea9e3c3b907764f1609686d30601445e0219116a787073432753c187720ef41db8b0915da09fc56e53bf87720ef49d653bd808a176c87b4c3b98b20cdc61d53bb87720ef495253b98d7604549db82f110aa2134407890b027e0d1437353b786720cdc9da518d8d7604549db82f110aa2134407890b231a04fa9dbc33b067a4ed609f91f70dcd4ece96d80b8a763023405c52f380864bca9d7c5cd21ed4eb604e82a0880b17840268404a75717848d251bf89f246fa9d4c6c1023611fa9d3c5d709aa0fe2979c5d725e54e9602190f6a7471aec37353a18d8e472a9cfc3bb077a015c12f4b818a362e029cec3b10e6e238242cc85910e14e6e3e19279843249e2368c87b0f291b3636886cca7331cdc3b1531b804647bc98d539785ce0ba414882510b754e563ea9393901204fa9c8c7990f4e1aca450c21b01b622842c853678192087c0eb52a9809600ac03b917307d520ce103937b106548660d3874b0aa547163db9218a2d7038c0728022a2a7495c1e54f65831a1cdc1ab43958f9219ac1ca877a9b230e7c1e84cd984364aaa66bc38304fe4aa215dc22501ce0aec9b34c7b8ad206fa5c0c15d0dfe13d25bec22507992dbe2358d6696c318145984b0d870a))) (q (q (ReplayFast.packedGroup 6 0x565619c950cab27121429b4781a1de1432396c5210a3a2b8a394c72d0f021ca2ac8c6dd0ec1563e05082a4ab1b07ec287558b842e056c907526d8e6a063c3b0926d03794a1e0ae9286ab130dfc1a28916aa370d14a8d5587854a028408752938f6e4a4aac2c4c90a1d560e1c08b6a838304dc0e0511fa23e1c9aac0c35b054555fe291957d8f7a1642907d20f0b1555ee17a912eaaf3144499e52fd87364b4a3b2c20b0f6615a429192fd0ec9547ea8f928eaaef01c49c04c3999020cfc61c51e5a3ca163aabac217042629eaab9d1630b1901d64498074aae307cc2a9556f9ad214846a6556d8ad20e04a8b556b82621392ab4c2f5271553460ad94d0a47b08441bb923ca48f1f1492388c0aacf1ef442e44f78dfe13da42ec21710b955963e08590aac7056c0c1485da71e148c42e55618fba081a8dac04d236a500aaafc11d02d955762918d1caab71c0419f872a98e7147c2918c72aab31d4447055578a6e120c29a55558bca101aaa9c1a7033e126aaa8c16b0661553e00c807eaa9b083c0e1c381122d07060e081dd0385552e2959210a80f105407782e2a34b501c8d242498bca01444488248aa93346c6658337165d551e0cf90e6aa8b017c132554388d614d2943c215250d55062358d18838f026c0e3553f80aa143aa9ec217271136262358d6296772cec5a68d890a3e366aa9dc1a706d954e60318262aa4f2cbca91cd690a46358aa8fc0eb2a3d36163df82152a4d2cee6c28b470a3a2cea6c2c5230a4236123eec1fd2a460b8a0cac1950fb954de0308501082d3b4e9b88ed2aa6b120c26e55338a465262a98c70102b6465aa97c7bd042e148c2c840df801e037a0e3c1c701a1499e28d9266aa2b0874a8a552d88b6018c20a550180225402a95c305225d54a66338345189d549e9c78859078d549619c8ad8912320c4448914aaa470d74052928eaa430d74153551b842a546aa8fc09d05c554769078590aa37148ca8a55198406043aa8bcf5722ae2302a8ac7c5259223028dad1b500e9544e38d90d0aa230074068449da6f61272a34d4690b21543e1268330aa1b1c04395550980565422a85c0592361542603a9507a2e62442a82c21f0192043aa81c19b06d12f8616e869097af2f645f0837517ad540600b807ea9ff07cc0fe810ea9fb1aec8c054fb82ba4a4aa7cc059082953de35d811505e553d630483eca9e7116ca5f54f198160e0c5ab54ef843e043aa76c1151c0d246648c8726a9130294152541f8f461e6ca0f53f387ba5222894c4b322514c262e09308a72f146c9f951b3a3424e5a0c3c217030d441610b91b28c6718cc88250ff8b8a43fa888c5bf222115ce2548572a92b12b4a4a4e3b806238eaa75c02f07d91c0e3d98702a25b170c89653898ab64e2263dc21118f54ce63db933891ff1d2c47f52778f8649da919c379246549ee10c927a83bf145c0ef54e989765362a60c5e7298152c610894b0a957086ca55549f8aba527a457c517115d2ef62568bbca4171704905542f805a50baa73c02f07dd53962e291189963157465853718a464dc2927c383249d537615894dca9ab09dca6a54bb82ce52eaa71c37d24b5508e1379422a873175ca1c4f6586f63d928dfc4cd237d0e563a08394a56f083c95b54e184464b82958c211256146461eb9190924f0f5c49348c18f8a2302a64c03729914d3e162934ea743134c9d054df8b822442a6ec08d0c4a0a22a6dc4bd07dd53662e383eea9af4a3c150533d8e224cf2a6ac5cb1e25534e2f385e90f5d36461108d908e07147438154d18e020c92a67c5cf04f55336146943ea997120ca6354c984f245c2a63c19d0aa553160308412a98707ec0fa81d2a98318ac2e485baa97f17bc20a54bd80ba081aa5dc2530661459e8b3891ca973087c0728206a96f178c12454b5842a060aa59c3e10bee4582a58c55d0b1925f64be85ba94b3083c10c821514b14e0e28b93828ae714eca398573295f231445354ad87424b8a343c6870b7552ae06c920d24254bee10887c525f524b63e2892ca953191c3da869e88ab036c3388454845308a43e88596a94f027415354a58f361e8c3ba54a38e820bd41c8836903f60caaa4fc18f293d528610881bca93f08440df549d86720cdc5a453838f7a4e0aa4dc8db10f64552703c6bb05e122be3de8217115e2e025dec1171c0d2eee5dd8bbca9331ef45c254358a7650d46fa549789661b9aa4ac1b50eb244a2a49c03107de21fc426811505e24e3c8ed54918fda202aa47c721166102060658080a91b027415248938fe6224aa45c7d72295522608d86c11049340e29d8d02a90f06dc05c5307a60e4692a42c8890ff64faaa38d4711101520e2f1804b04de0922a40c631054d51fe10e87c50796455c7ab547d976215746b2547b802643daa3cc47907fa1f52a3bc0db04364a3407f400b8a760f6c6fa889b0fca22a4411800b090151d6318866ca52b02b494a54738a765042a38c7db0c0d1f863f083eaa8df0ac49d8930f07e151b62bf85830a694f0e02885e5080544a635c91f722511f7e45487de921f18949e1890ea8d7085c3de858d28d3478439554678d761ba2a32c15d042e14643db920f0b19518e44a83f08007188c45388a911322214211800307e1518629d87551ac1517e2eb84d5274944c68988884a8bb13241fc4e178562385aa10c5b50939) (ReplayFast.packedGroup 6 0x57ec0558c6f23420f9400a850f2c8214d4642d0072036404429d8a0e98df1e8c3cd86ef0ef20e44335868f0f4e4a3cafd8c6f233e14d4b39471f87221de20d7c1af0cc20ea4064936708ca06640cb94ff2b76439a0d7c6650cd61984235879b26da18ac31f826901ee1eb43d187ab0cde1e9c223823508ca570cadd8691298217748e185ef088610e464295e1020a06bc8cf96410a1a141c00e932703f6126c05586f72bb656aa0d7cee91fa640747bb8ffd20363fcc80380510b8200bc04783ed10fe222444088290ff61f6c12580b50c16500c19c81af0e3e48d468c4c858d2256ec33787a70a2214dc29a86f72b562d0c1c88c852bc2347468c80672c1a32fc58b56738cd63ba47e9966923ae34747f29651061e406c0d98f28ace33b4c9b88b2cacdf1f0c1e5566d8a1a467ab14ceed0e363bc24bad629068a25d2b35c7c30d3d45168a28f26a45748ac34e52c994221f149649154acd33f4c80e871b2041599e0908152a50b366c66f8b472c26056ca919284accb09fc16a5661a6e23b4c58e565daafe2c5aacbc7c1246932fe3de9235197d55fe2918d18a5e3082c9784c85957655fc55d866f0f4e3214acb887910ee1f1446b88fd0b221a7cb2e557f8cde1efcb32965f10f221dcabf96608f0708743e2859122ae1e0aabfc8d711fa55fc34f8b2eaccb1efc1e583c9068a596c55a56618cde565c3df83cb10ee23f434f8d62971f59845c7837116d51a6e3e1869b2cc748e492c4c4986fa0dcc624566186fa0dcc623559799022f3c1be8cab1b3649dc5e753b78f7e1c04a4e93b6968705acaa895971685597e1a2833915f931ce3288c732379321655d8c852cbe577c8eb878324b2366ab2fd6512c9e1e0c1be8c3b15c95976a918b4c990b0f0c1e587c31909596e1be837315b559665d685231569595e631852315bd32165e9837d19092aeeb068215041e2aeab2ad65506ea0e045c756559a160dcc5e856538a6e121c29a565197060cdc55f5125a5624494953564fa93a3382b26c337196959062889640940f281c4c24b93ac9a0dd41c08b92ac9b2f541b98d0e8aaf155c68b564b8dba14742b291c4ac935024394564780a2092ab22c14f03b11a8e2b586a2a29b1ecc291914cac8707d42cb48ef902223bab13c7bf2c4d59063c0919e94d70dd41c08a6a94db08541058a6cac7f0e341b5563d843a1642b1dc6670b7558e647d875ca8d31ef437f851728d158de096849aac6b0e641e755dd85ea57741b4555580a25552b19c03300fd4f7eb1993df068a0cfc54356339526299419b8a888817102c03256318d4a579a9b8ced326e214846a54ca78a32329ab17c5230a363292adbc7a30f3656dab16cab306722abab15cb0906722be2b14c975067225c2b13c7b31a65281e503833713e158961c682f52839551e0d19546ac471f0c1e3562184e60cc2b0fc5371fa558763df83c6ac372e74677837b1a65586609181528647056c191561786ea2e22b0ac33915d1584e3de87bf1a5d58460728064ac1f346c6b48345165d583610e960b8422085c5595609a9760f4a6a3c5210a36351ab03cb271652144c5984d498aba159c6a45605a67a467ab01c5cd2b49031e10f80c7021d58062f78410abff089c2cb551983ea5462afec4e50a6557ee03194beabf31e8c3cd86ed0eed57de0b4816b2ac157d63d3850f18de0f9434355f3965a0d146b25385868a350a8cfd385233d331e0ae815b198d1e067218780abe32c741058b9cabdf3b4c8cf55ed8f7e1f0c6b44c958a2e3252af3c5c92b491bce37994a4891b1e8c3d385b90daa123401155bb8b6656eaab0c7ad0f461eac3cd95e6a273026c04c820685bf1eb43d582dd05be558248ac7ad0f562454ac7913880bb017420a55eb8c6a0a92af4c0a5040d579e8e18266abcb1dd4188877aabc70c0c1b655e18bce17c413d515185da4542aefc2f5271657760fd832ea6e34dc46b255db87220a8aaecc01d02a54ce639b83792671575e1589398abab005c20a520f8a3e159c90755d3873a461aae8c18f03e1573e9908354ab9b15740c79102aae70f9490c8a4898f715a4ab98c7a922b18d415147e98fd22452ae5c8b510f14e0600b80ef251d31be637850e997f4e0465f55c9807a021a4f2c38f13c956f61d495bc93cb0bf4a81485d867e21724bac975067e2792ae3c8a310f154b62f7952cab8b086c2c855c38b6216d434855c18736461aadfc15b0e02447aadec0c926ce06640cb90e729fd566e197832d02ce098aac9c47311662e02a44c36729120da2639c1a3054931beac9850c90bb085cabf91e10a461ef442e472d8e5a2b946398c808e5b1cb4acd8c6eab7716dc34853f3845e4fcaadcc7a30f361deaadbc6ed0ee956d62398b80ab6718ac33655b183360e3c17a8368ab5f18d4a4655ada3c21ca2ad5c7a30f361de2ad4d39d0e6e0dec4948760ab4f0c0c3bb55a58bce1842345c79b26d91a1e3458686ab470bf41b44f5b8f661b743934f539eb6128c7a955a198ce2b7c2908c5eab3f066c9c5550d849a54324e0c7a30f4e121437886d493670f941f089c1271a26caa86c2f906594c8e285850702d21052721c3e507c2141a61dce4318754c161f286d30b75240e991824d1205217642e9381260a5432acec39d079d566e3968c7315c125b64b685baab3327342dd49c5938a16eaacbc2f9065d)) (q (ReplayFast.packedGroup 6 0x1df2b57c0cf03b14d561d3877c908b04c445f41dd86e209fc3e1867303ba0b5c0f081e726a90776422916510ca21c41ac81dd24b1050e306860f22c104f60a1800502795ab69b181f722352d561ba8b54ad5706cc0db8f1ea4a3494477656a58732461ab2acb5718160dec5fb561bacaa586ab13c7c10f6e34d2a6dc02929b5584e2e294eaa25b00b489641df8ab2077a5f0c63517c1581e3de9626ab7b1d04ade4a6d842629b2afdc7bb2c25567639f8554aaa31f2cace550d8e165432a68c33f29a14a0633d9280a9d300aca7449e58e8a2792a9fc73f24c954e63889550a8f317dca9c535b8e8e4d6a228c57d08a120ce1f08832a5cf0f64a3c4825845e2092170c15b25cd06be0d783a70f461e6c170877a8bcf0164a9f42e18cd606be0d782e10bce5abcb5542e1ac0e4d8417081af0f4e4dacafd80390106015c02c90d5237211acb208fd2abf706bc170936b2d62581cb5293610e9e03dc3d3846b2bf659c480f8fd31fe63ba485791b9005e4b74aef96ad1f355ac61708033035e5aac37a823cac0f11acb0356af8dea185ab56c635054d579eaf39564ad571e8c3cd96a50ee9581eb529606ad53358c6ae855d175d5a9e02c80550a1e14d2b52c1af2d2a0b82b51c7bd0b195a86324969f91e60fa2a42c02f290a0fb2b4ed6690e3a1c848155699802600640415695806e33bab42c059010559eeb4384bb097a3cc2b3cc377179d59de0fd8552ac1715b4a45c8c511054baea45887ea28b06cc0a0800901693c16b4291451e0933be2ea823c88df11bc79884c11e4111be26284c31ff50b860d787a72cf60b8435386a92c1611bc975951919de0cc48dc96759fa658fe7eb8e9d1ed609bcb284cef8f4e1a1434085f119de566a975c39d25d5582e170846f05c21a9cb0355ff86862d2265eccbd066a0d0c67045f18be20982af2c28d2c7d48b63e0922d0d3d569e5f4837316a53b2e6008ecb183148e691c966ea9830bd43284be18be22f82907ce9d1fae09bc7b542e185c25792765c34515912f7e627892d18c52b0e5ec8ac3068a2f7a749cf8d1d9609b47494f8d84e209ac7c64cef8f461e6c18595a68d23084409b920e85c311ac17086912c1659c2348c1af2cea1a4431f866f203a3aa47e9827119dd0b86221879b0d2257fc3b982e1061e1a6e273967085c31e6c34895ff07524d840d7863f05c21a6a677cc15182e2b24b2894c0971f2e3c677469188d61a4429b960b8dee56aa91dcc0117b60df45ac469188d61a4291ad23924b11a461d481af26c21a44288863f0d3532f6698833d1979301e6028bef067230923d5cc29180e0d14568469b86de19bc3d392350f561a6c181832d2a925834b4a47abacf219bc34d96952a2a582a348c5112d320b860d7967b0be25464a7f93610c5618fc3d187ab0f3619bc3d3836f075259dc23584650d220b84104969524765a6e68d83431ad15a663d1879b08d61de4b4bc6f70a6d48ee337923b2cf15a5633795970d3559ae38c94fca47348e4b3552c7812e4b1a62bcb6d18ad5a4e6298b6706e631128cdc051233550ee015943aa3b7045c25891daad2300aca7e568f80564602b46c4cd2c315a2e00391daad1340842638f28ad0f3fec7f984bf1e415a1678284b3098e3fc2b41c6b90dd15a068ea8a04acf759ecaf2567f8c0a3592b3ed1b91fa559ee0d791d0a477565c91d8d18acf3358ca8a8d1aa4771f0c3d6923b2cd559de6008c1724e22d62b3ac5e70c2559ce37a9672a83f1e8c3cd8777283e59ce377867eacbf30145ad837317f551563e094548d3734646b28d630d362eb291acc191802305c60a87bf043a48d2b2ec37d24e11a6e10786050d35594660c8c150a462b22b27cc19181e147460a4aff86722bfa857c5bd0b8a42ba0d7c1af2bc959263118f96ac6f00c42639180ac5b01340258f70ac0f57ec29b46d38da658da96ec6250562023496e80b699df33bc5ce55fb8f461e6caf8c6f70ee95786af08b97189e0ddc67453719f260ac47f54fa1855a435c7d04abb95764dc2af2c7a30f36579261dcc3b15b9579e3e0944699df33bc1bb8c54abc357841be8373188157865b183711711576e11a8022ab870cfc65d55259876549457255bd87220daaac2c5372b0a14d2a94c33f2b7d4b269649650a9831f0410b9234a93b21a442392cea6e35834af84c498f7e59241e54b6d98922db41b88b90a5930d14b16528f84fe4b3a6a3d6071a8e353c28a8d56a50b087410a8b2c990b5274b278345160131bea948ade8f5b08541078ab4835f1e6c9b6846b0cd606bc346868f01ce10e4637807b29f21eb43d183e50a9e007c3cd87a72c82281494287790dee14dc6425285803e0e441d4928f157609349648a0792ea281a3d6c7a30f3619940d791a10dde1de433586612b7a1e9ca86868f0d1a31bc086806701ce111c221846b26da579c3d692851a3a5974b3495c30a6d4a163d1879b0dde1de41b786610c7e19bc3d394c10a22467c9918485250a3b4c9b8965f1691530633095e70f461e6c377877907225304b3995c38a6a13f44e095bb860a1392a60c6612bce1e8c3cd8779072214dcb3947ad8f5a1eac10382730fb94a1655d83c310ee23f4b3592851da65452637c1af01ce111c21c866108d61e6c9b6950529fe5464af38c6e997f063c2ae94a098df1e8c2aa868f0cca1e9c13d82dd049a) (q (ReplayFast.packedGroup 6 0xa8431c8368af4f0afc152460987d2178c3045073a0e6419c25e8f3ea0e70c54839579b8c625e6abd2c03107d941ce83384bb20e55e8e01797a18b82178ca7a579f857e5232bced79d1ec60c3c84f579d862a0c447a4540d861e4272145c34d281a0a2abcdd481054602841744419a8f220b4913912f0831482601884c324115e6607382e88e0b00dc03f453d88361c1c38284f507f614f422f866f11c15e5e108855d0b1d55f610d957caf2b1f1c90142f18d760bc2903d20702793e861b78fa11db15e4e5ed8a7f00e22b7a983d30729bd5e468168ef105623e8abc7c30b225d5e360bf93eea7af012c13593d6af17176411e578988ae5c12449c89327dd57462d885ab0c2143f606d820f075e15f4b37944b10f2574443b88fd10f2228c40287c304321a7c33880db0b7a114c07e8623016602bc32790fd2e15495e92b80faaf0f0cdc91c5785831a0dec0df5487811e521abc1c4c129cd0916426822b0d76045441387d5048a381a96bc58325ad5e0630b9202aeff16c42d58616aefb120c90c54cd8d9a0c021aac18d06a938f61108e3ca76b1ae408b93b4891706842458550871b3e447db834d1f9104061c694cc81f703ec0f08100adcb1eec43a8877123623f4b72872aaef70ecc0ad8816aef31b6c321875caeef07ec1b457758f72063c2b192eeaee7036c9cd535386e6496c0c69352aee31f3c1e755a38e8a568a1d0c3a12e195dbe1cc83ccaedb5afc30956b38ed65acabb5c5c11ce148ae9159212a677191c39b827f0ebe4cec8c255e985420284af4570f8ce6511e3e094472dd14b363e092cd2dd14a461069290a5f3085497c555f82365c3a987d55f040d02d698780b498773d4c61d50d38b8a17042e390d2a19f17042e390ceaed316bc2d48610aecf4cf4a3c9538aecb0bdc19557638f460da2a92c67f0d654e56115804b02f24e52858c4572a1542b601681b101713d4e1df9524894f129c7b090b109624312253cf53097a129c8564a63842a086453156abad563b340da8ede8c170fa48fd911085e3178c18d826d0c1623a4414884d0496001c1785761808245c2bafc2c119dd14be272852eaebb04fca488076a86750cc09f519b8456466abadc4eb08095d6625794e723f65a0a81fc11709663cde35c84809e6740fc79b84af1e6540fe26384b1207d0a268868288aeaf1f3c3595755a8f203ccb8257538ad208448e25751add2455cb37492b8abe24aaba7c1f522bd5d36183912eae9717ac20853238d8e133c37d52d1834a4c8a71ec39f25a137867208e3d09863782ba4c31106160da2b97d7412e5e155294fc761253e5872219d7410b7610cc2aa574783ee4d8aa63c6c50d8e531aa04c1a70e960da298fc87b07911c96a0487248d4715ac98f86a2ae5f0f8c2e8972ea6470684011448fae82123cba285ba891f123c3849322ae8b10b42a752eda5da0f1aba1c5eb0a1d49fe0d3927eae831d0c3a385baae7f15e42bb8d5a9adf15f42bc85771af214ac6b755d980225762b9ec5e90e1216eab9dc04309a243dab9cc03d01a15cde44a8096ae6b130473457338366226cb98c8c70add00fe01f90f6ae5f18bc2dd53d3805e5c8c44a83ec884b372cb978dc71b4616c49e940978afa15e404b86290849363e2bd85771a0e31dc1bc8d8ea7a74f4c6e65719ae4a5c64b9657238afa15e4b91572f9b9636dc6e391bf1b995cb62bc85772e515cae2bc857b0d7211eaa57c5790af61ae4255972b295e11eab95c5790aee1d54255856cae4f15e42bd84af0d725c9c1f857298eaa15b2b93d21d08f55c962be85790c4610729eac57d0af64f52b91c08f083d5c860d9971d295e15bab8fc1b30add5c762bc857b022e11f2b8dc41f2e33222c46157178fae1012b8ac5770afa34fab89c1f50a115c4602684008323443404a828b03221f52b87c6c105e15c363e583ceae17188c2114e4f8bc6012c43f8e4f10524d12923c21d248d5c160319704ae130ea43be50dda1ba099ab83c1b322515c162fb8414ae071c3428656fdadfa0b92b80c5af0b52185a9a0cb5900e22ad2367c18d26824a9a365c6cf0d961ebab7fc7090f5e1b3c28756fd81d60a9ab7dd1b10bd60174031911aa1d31ecc39b92a721d21d82b7cc6c50d861ebab7bc20d070602cc0df56f58d76046c70388ab08fd5bce10c837f07914c961069324ade305140a591eea44b038491256ef870232fab1dc5c90c21196632c963a8d3f19c434f51538432454ab76c6ff0a361caa8a9d15301fd23be4778140add7057437f87bf079621d440988b3123652d45c084b30e4d13de0ae851b09ed205640a966eadd31f04ae256e78f76571446988d5123623f439196e58f1a1a82b71c34522a95b868109027096a3feab6fc5f30f5d5b76a6986109b231f446c84c918ce219cc64856db9faa5b667ec87551fb55b5e98882e90d1e5802b6ac02323de015c17456d3843248d2b68c3e307be112ab67c2190791210e339869f10860b62b66d15301f938262e88e090cd95b2e3638494ad9317b430856898b621842b43c67311c159eeb3d96892d0d5b1e4dd8022ad8b16c402e446f88de3fd481384c71e555b0e2618ff0ad8334e46a78a951a9a344c607860528955afe2d385af0cd95af67fa901309623caab5dc3ab2d7319ac3be56b78c5a19b2b5ac7a30f2e1acab59c7a30f2e050c35956b18dee) (ReplayFast.packedGroup 6 0x153c0f98797137e0dd44be49bf931e0e044bec3d1140921461c18379131d1b3e123831387be0f94288831310a23d44367485190a20c4e28883e107ca25f428481f51c861e642cb83df1302293429089bf09ba0c4c37b8a4e86270f941ef851112fa0f8428481f51c861e642cb8981149a14844df84dd09be0c3409886d707c61e842a781fb0e9e1eccbf692b513360c4c105836924d928be338923492fb14442dc85ad0b6e16cc81b897d1e9a5fb451f8521145d3d3628883df07ca3d347a8c4dd062a137a7a6d037132e16dc2d985ad0b7225f401083df002a0f945178153026e436c7a884a11e9940de4bb851b14313ec6360859e90a3147c42840e981d2117a7c5c75d1ebf1cdc39a89fa9daf0ebc1da894913b938ee521927f13f9387e3e186a0946f19c433989d3944e5f744ee49bfafa628ca4bdc0db12b9214628e8984909f5a94502482ba30e2812367d7d312f5129e50497dd13a512969ec96ce87fb1cd43dc8760850702cc977420184021eba123cfd307fa091c14184a5094d091e1fe8fd33022603402882ab29921b3c86790ab04e60f841f290c321723e2c2f2824687fb603402882ab29921b3cb348fbf06120ff2367cfd300a20aac8558269301a53241f08283302e129c18d84a52abe42e4427882b1ec5129ec068051055642ac1398f76894b60442e085e3048f0c6c123428387ca4042123c22b00a20aac8558269003e16dc1ea83e10d82557c4278853105616947b1824705060b3c1528fb087fb12948ec8a3680a30144c084081805a4ee2028d813094e603402894c904f2387a028c05107fa129c04083e529d6221447386cf10a204c4187940d2f3a424c82486b9095e4442428c4a523b226fc11882c90cc65ffc84e46cf8102023c01783fd00a253ac44487fb016e02e4106888511ce21fc856948707c20f947fe901d2022408479484af0d721b3c184860b1f6d014618886d707fa0204047802f015a60341ea83e107ca0c2c18a88512f3a424c8429037022e12c471d822f10fe222442687d51022557c028814106323b5c13991ce90a30c541fe8081011e3d7c3fd888910a2539a7afc081215a3ca2428c31530310ff6c0685c107fa09e480e459f82360d341798851231d0ff6040802f011e0ff42538e1f21550ff62e0859f0b360f541f083e5219e430c85c831506163d7c82084b107f9387e2d685b30cc61852253c081011e00bc1ea83df07c20f9470f859b0b3e171c2e290d12176431418a830b094e0ff48214e1fa03e188c040808f005e60341f690ff10fe222444187d711161fec0e684212e1602dc05c913d0e6a063c07b820d0f6a4724c0683e107ca09cc7fe90111c3e3ddc228914a8103605400d980d1dd242ac00a8080b037066c1b2581987ca3ca4c0884b12021605e1858fbeb02b08c44dd581387c6401aa0cc7f5111637d2973c7b72b99057e956815e87fb046c1f5887f111622943ea842107fa4ea2367c6b90dd22294445884d045e046ca0882f327524b9ca0c92c70d9d60461ef8ff2b01f25244e9577785ea0cb419587a12eed5c5eb8b887eb01b3aa4c069021062a3ca47e9817912ed60361f2901107be3fcc36b84af09ba282ab23c5c51221541e1f183e50f2e1f2c2a78a48a18f541c03b50b38a764f427b1c5e52c8d12961ef83e5094a42cc7b184b1218d602e1889809862a0762c03c7a10eed60169c68a3eb00727cc9c68a40afdf15a42ad97eeb0030ecc1da89cea56b5fa495a89a0afff26a451a8605146d5ff60d792549293252415d8a04900f1eec06d86710c0a201abfdd37f13195fe69bf8a04afef15f44bc57f587c60f944fa927f141d27be4f7938d1475257e323939892ab238c38086ff12aa4e344af57f183e60f424a4c94912b15fbe4a797d512c12526502937f12915fb61ef83e5029e137abc0c2132a614ad6bf78a4e929328144a4801f002a034411891fd2fba11c42d685b30f9e198cbc04a53931a4e344cb494993225fb4b6897dd129247f433180210036007c00a8a1f2d8e282450880b326952526bf696d10c7e5f742d685b70cda49cc1cc82ab041a461cbfa894914a6293c4fe97e906f63f9a529d7f113ee28b4512837b271125261ea8a53129227fc95a8a4aafeb0f8c1f293330a9e5fce0f9879707a15fc6338922d0ad25fbe2ae8a48afdb0e74b6886612fba461c23857eb8ce2565a33cc679256149b652189fd06f649b2bf4d7e90ac615a452157e99336156c4cc57e7afce15ac2b48a32afcf26542b2899aafcb053c27257e38dee1372bf0c37b27315f7e1f183e528595f7634783e107c603cc22f57db83f607d40ea57d981920762bebc3e107c61a0c22f57d5833a4cca944ccd925124b3abe9c523146d5f461f083e502b605744f5477f81e61dfabacc5c72eb127ae4f5938d145d4536110839b03a9217e10b914d10be5342be7c3992ee15576aae8b16af9b2cc41a08d36af970d1c1a18b22af930dd4b2557c7a6a25532a5fd32f297e0ba2be2c7af0a8e5f0e365849aaf8308442ae91e4af7f0e9c16657bd8ad2084490d57bb8c5618b43d753878a46056c19f9386af7346842dd863105cd5ede1d281d8af6b1e5c36a429d853a1a2492a57b3825a449abd8c1f70f360b9abd7c6c709355eb61cf91a6aa27544c86657ab8f2e0daa7b3d7ab1ec212ec7b357ab897a131c86857a9854a))))) (q (q (q (ReplayFast.packedGroup 6 0x11944b341bb862608442c688db0aee0f841f291032ef60574c0289f083030c4c2b487b70422163446888190b7216b42db83d50b665bbc65f8949140a0dbc1c1837b0302252c4f0959914022df44b3815f2f9e29420c0c3130ad21edc108858d11a6204c0c089e702b60cfc0c141818f6e15a40c783130422163446888192dde252465f83830e6a28141b784510b3e06ec05888cf117a45dc047837b0a8623ec46988b310260f541f083e506324e34be7875d02ba13dc23b8479030201a407c9103076a1e4c4a089df289248b43f197790bc2188c411475d87aa25144fc8a3d02be26722cfc3130422163446d8577135a0ed406c91032ef605744d9445188a22df4bb8896488a30c4c3db858d11ae15dc1f083e516fa254c1da867312a9091e4d683b50ce6238c37f87011365070e0d683df07ca070cbf2896a838706b41ef83e503865f944cf41c38386204c469952e838706b40e183e107ca4e342c383130a6a091a0e1c1c3067e5fec50341c3842e0f7c1f284e5062604c40a7818302b626320d6c6d7035a261c52b81c32a5e234c48d8451068a5fe20e1c1ad14ae261c36b89a10f7a085c2bb831307c20f940e18949140a278c1da859f1242114419f89f3271a29040ae952f119e1d74ae680d301b203844b48a2d21c64db23aec3b51492541c999936d031225a406c87e68b3f235ca9744518f7a0c4c1f083e508a1070e3de821706260f841f283450386114639393830e02600a0e1c3131242248c46b887b29620f1cab98373140506b636b83130f6e167c0d68949038611444b58993068a1c9c49088d72c79114618983e307ca0e04ab68569137e0d1439787350a9e25fa0e1c3e307ca267c1c08569137e1cbc39a854f148d06b6228859f0f6e1b5c2c3831307c60f944c7854f256a06b4502960d1eae234c46888db123623ec43d81c3133e291c1c083fc83870c4c0e1896b13260d1439341c38702070c1fe834512fd06b61f283e30a9e127c42887b70dae15dc189876506de26243cc87cf035a26144bf896b12de260c39a94b106f60ed433988cf11c21bfc38089b512e106b63e7836f07ca0f8c2a783df0f6e15dc18985b90b5a16dc2d982170b1a233c46888fb132e0dec0d881ad1332291cacc89e114a21cd4a55875d12ce18fc065844a93330c4c10b858d11a6246c3cc899927061c9c38089e7136b0f841f2938d2bba27e24cec3e107ca273c9c689d893331e6419f817113322744aee89ce93331e6418983b52206034c07090e313ee57744f44997933e262c4cc899d13260ed439a9686931321444cb96351311265e42886d70eca0dbc00f85b706f658d41e882a5136a07cc1b5498f8f6e1b5c2c383130e5e1e5c4c79333256a26fc1b7899712fe25ac4b794b104220e040d888d5140a43c48bd92b31299265e36b872f137e0dbc3cb87b70aee0c4c10b858d11a6233c468891b11f61d7431f899707020f3c50249978f461cbc189899f13160ed44c9872711c21c8c1a286730bf62814bab899c93270f841f286ff0e02294a4c7c7a30e5e1e843db857707c20f8c1f2818903f607f4287845f131e15a44b5899f1316265c4c98217076a057437f89ba931f0f843d083e503f6143c0f987970e5e1b5c18989bf12e628147ab838111a625ac4cf899712360d149c1497386de0f42428c6d7003e16dc155898f12e62524502831106160a943b28851144b0d94bf98366931f1edc2c3857706260f841f183e50ad25fa44b5899f24fe4ccc2a78217131e06240fd81fd0f421cbc3d183b108be143c4c9899702ba1bfc4dd898b129256241a29414937719ec9f0476587be0f8c1f289bf0e5e1cdc39a87310a9e27ec523899912fe0e143b2813320fa423484a8003090125ce18983e307ca08741bf8f57238a234446d872f0e6a23ec43d854f149a25fa2cfc4510dae04c4bea859f0ab628fc523897f12e60dfca8d4973947e5f542ad87b7129228144ed839b229a07640fe819b015a03244fd97ef06f209fc99d9289148a5f5c512459f82621edc189859f137625cc7ab858d140a086c10b839b2fb225324b9d7d50f6e234446d88fb10f625cc10b8a4d140a0e6c8a6819b1f16191c7af876106f24b4c4ff4a4d86fe56241fe8a4692e75f544bf87350ec20de41bf8973140a25b60cd914c8b3f04c44e6445188a2053c2cf896d147e0c447a54a3fafaa156c4e189cd819e5eda4b6d7d50f6e1b5c00f85b7055625b42ad8a4712fe085c4e68345129228144ed839b229a066c4fd827f054a3c5a4e6c31307c20f949cb95bf12fb28e49c689ec92db0c4c7a5839b2d01167ebea87b70dae0c4c00f85b70b3e0aac1bc837f12922814152914d033627ec4b987350ab6085c78c858d055e1afeb1c88d08b3f0c2c1b781d92faa16e42d6801f0b6e16cc1f183e50d7e25b44e689c30ab63d647aa8f351e7a1b042cf83451e322524bd346bf86de5aba228c6d70b0e127c1f286cf09b211441b7830712fa4ad47ac8f35023626fc39a94310d7d26fe1899753238a085c4b5497d8f6e0c4c1f083e307ca4ccc2a781fb0f421cbc287832f2ea6265c4c6896b133e057437f833f042e447a228c7b70b0e0f841f183e512fa3d147a18ddf1e8e3d2c2b497e912d64ccc2a78217031207ec0fe87a10e5e1e8c287845f132e11444c9497d8b0e25f495a8f2a92fb0f8c1f2927f2666) (ReplayFast.packedGroup 6 0x28dc5138463149506fe0898a190dba0f841f2938d06321ecc39b81bf1472064c0ef83792c961d8410e89291292218c94d899c83bf0034189852d00a106fe50c81df0226286436e800d062614c44bf933900a106b623587628227253c50f4081929e287c00680810ad6282a040c951001a0204108820d146611ac4ae4081835a044cbfb8951001a28844288a190f6607bc4eb8949010219c433a8677037e00344a8894912860dec50c87b30e6e063418983d511b624d42c68761223a5f8451986d911be11ac0e6895d0506192a0dfc37b263d02061bd87b30e6e06341d887952b52207c43d886d0db606fc0dd954d01023d920f7c37b0e6e06341d883df07c619ec3ca88e5103e23ec0df92952fc1044e0d6895110a20dec50c87b30e6e06341d8800d07aa5f74232846313ae257451a820d01b219cc4aa81ef0f2a56a440f884b10da1b6c0df81bb230a0b647b2808d005a044c1438245272506b64a8885106f628643d98737031a0ec4006820b2fa206b44eb89531442255423280d912b92556189910308c228ca4a9c57d137506b600697d10416286418997dd129228841a29517035a15f4519887903e211ac4bd4951835616e42d6800d129e1bec01083df002a0f940a98f04929f5f7c447846b129e1d8e0068313003600542998762929f223c1d88a0f0e72251c23481930af228641f083e5271a25dc50b895913ce1eec33880db2f01252e2308a08928f2824230888e928b0d144a0c2152cdd214650c800d07c20f94428492191aa43c495948b1801a282a447c00d0a6e1b3a428c6ff0e0227aa427c3e107ca1bfc380897c830306bcbcc400d94320604508800d12ee54bc469891b07c20f949c687bd06260f7c4f3815b067e16cc09887010e4e1b5c2724845873a1de23b2d49b2c7916ce10b951c801b060400683df07ca14d4bf1459f8b82482c2f091ea8303060400687c9141a0f841f2852b2e26165a0c0c18112ed14f6452890b2d05060600681812fbe283a0c0c7650b3e00342d9881310ea060442788450f7e50120c0c53d03021efc1a283ca830305742bd81808b671d94006815d0b3e15ec447885103032524502839d230e0e743e5853d0b7216b400f85b70b66266c76b896313ba063c0c08821108e58d48c19771054a27140f98a4b2b7a461413f89fc90a31bdc18983df07ca0d14428488f8626003437b815d07be0f94427884510a355aca5a4845908a00323b2c00d0dee13a42c385350ec9213e1a28845a6c228123b2c3df07ca13723b1c07f30191d762df888f11b1167e00683df07ca1bdcbf2453d8416084c4a744a784364b3223bc3e307ca23849ce87351c750a160599498848f086c90b41c38f6e5bcc8ab95c481270f841f286ff0e0227ba006c00d012628420dec23f2449024e235809313220c4c00d801500fe60342958a1f08d2091c1ef83e52faa053c0de84e5038625dc109846112b5091e3da87b314a1070ebea81bd07c20f8c14281c303fa091c337845f1411091ebea81bd048e256406c84a6848f5f54142847708a6091c50c86ff1419070e36b822303aa070c1b783a510e623ec3af84611452191c4de4479871e4caa23bc3af07620ed44a48a0512da2742229c57b0af228e2142c735141d091ebea81bd0446238443881c30312465c230897902ba288a0e1d14d03aa28141b783c8837b15f44bb8a19142e28344ac8a0f02ba1ecc37f867101b6084c39a81bd11c6465c45a88a3170214fc22941bd875e0ed4c074093943e00340498a10835b0d14aa6418181b603644e9409387be0f8c049818108961184234863f109e083c1c08a09145e285a0c0c0ad019611a4230884f0702282450b977312b1024e0d5801f002a024c23580d0812716b42db96d108d219b2006c977143e070c0d6800d0126252450283130ad21edc108858d119e218c0d5857707aa0604523894713b60ed40de8131026a091c7af89fb06f63d94953818d19ae26fc35d828513860b841cc87e716fa03644b04247870a091c4f6885f08a30bb418b4247870a0bd418b41bd862615a43db82110b1a234440c88d310260f841f281bb13f606f40c1946502b625f20dec385003e16dc1a389ab04620f341e782a503e65eaa0ddc37b1161060618985690f6e08442c688d110320f7c1f183e509ca4ccc2a78131031207cc3cb89730379024e18985690f6e08442c688d110320f7c1f183e52ada0d14523927f14022114272400d862615a43db82110b1a236c43d800d256e2812006c18f062615a43db82110b1a234440c83bf129200341b783850732024cb7b859e812715a43db83130422163439a818f077e252446b8577012606ec4a8824708da271a049c5690f6e0c4c108858d11a223ec39a8763031e31ec467886326b20ac4953895708da27fa006c3bf1292063c39a83130ad21edc108858d11a223ec00f85b7001a0aac1c182a518f61d8c1588f92801b0efc4a48181026204d409985690e6a0c4c3db82110b1a233c45e818f0a8645dc46988b30aee127c1ea81bb08a2167c23c980108ee034c0f5809301b2036c06b8941139e2754006885f0a7a22b49d44479877e252418985690f6e08442c688cf10c65f3c18b82ed05ea08c47b289ff13464ab44e8447784220c4c2b487b70b1a236c2bb977b13cd11465be895883770efc4a489e1076a06ec07080d91456)) (q (ReplayFast.packedGroup 6 0x277a4f8d17312f114f629e8bbc93df222c452943493db44ac43f884d022a1aeca7685c7225613bc442833f27e113c6278813e8aff51b42bf49eb89d627849f293a88b072cac596855b166515fe2bf8583233e388a3cecd670f3a2cca4f4d4210869279ea3e8d5e93c700c490347e180621f824f0c4eb2295277e3188773058619b24eed70b00123cda4edc5a32211271e4e38bb293b3198430c48c19182537a4ebc14f229927560ae85b293a7087491a49d18a3a477a4e7c49b0d8e1cec3bc49c7ac2e2e5a4e2d43d15620dd455949c3849a543411a823702c60f464a5897686d30da4aee832f0f2e0f4232fc6550cbe16ea4dfc9bf15e2148c65049bf8a3a147c57a49bd876e1f3c36549bb80620faa4dac6bb0b861d5c31286e912164434426828a936705e49da49ad8b8e13043aa913107e126ae442888111ce1f6c86c49a981664d224d1c7f52761268628d9286933f086c07e499d82b60574448499b90325bda4ccc27f293a335a4cbc5c90cd9265603094bc932702cc93c49918f961bdc422498f843e03244c6c96703a5262e054863b05490ccead882f512660cca4c4c0f10045261e0f58184930b0df492449838436592a4c0c55b182525feaa991bc80030004003813e92fb045c24040658bda17ac032802292f714ac2cb81f5268d22464488f6292f300a4a0745ef8bde5b7a006c00d2f711966006865892ef003499a4975801a5aca4b9c00d2e5d123e006848e886700342194971801a5d024b7c00d2e7925b6006952492d700349684969801a5b524b3c00d25c9050e006814292cb0034b784963801a4a0a4b0c00d2ce5257e006941e92bb0034a2b495b801a2d0a4acc00d2bb5255e006954692ab00349744953801a5822343c00d0d0d2546006931a929f00348b5494d801a46ca1e9c00d07a5051e0068146903b003440e494b801a46824a4c00d25fd251e00691f48cff003433f4943801a471a49fc00d127d200e0068802926f00348b04933801a43b2497c00d21dd24ae00690e68047003401145bb801a16ea326c7550c9902ee05d87550fee1fec47388f90dd2168c49b4825822a1aec412420183fe08021fec38107f914c61bc853087cb0d0c1f249298ce6387a48ac02f07d523761c09774918309ac72748b18e7e1dd231ac21d2ea10b7e16f8634911f1f14b1e486f8b8e5e0a436c21d14c5214610c966e82c7058cbb2484f8f8a589a425c391298120ae00691ee903f09ecb3a4815876654c23b2c02d22891d8e10891e485c308bc1704733877e4b2231ac63512291b6e19b8d848d9f1efcaca43338f420cca33bc5c50c9106fe3e081be8b731f248ae45b7a41a163a1e8c1f507a10d4611092e0863f1814350431d86a20c7418f91968b5b036c8a9458d868618141224589843228ba1fec56307f91586196832b0f325d3a298c7b512bd0f9630283e488ef088c0e943698f421e641c297f106d111d627c931088a700c42e3918c889f0da41b2863929190f9610e83e38ce209121f0c6a70d5e5be21efcd67175a158c6ad43d5806251441f743c78ac215ac2b38d9687875aac7a743978422083c1068a90862705e40be8ea8850f29641e142458f8648fa0efc215102a52d20dfc21b257106b63e287648327117c23840518bca045c8cd4021875e063ca09401f871e087c06491aa80371edc2c640158056431a006c88f12ee11ac00680511432008400d801f07be00541f1895913ea11a41ca894b0426024c50b80d12d8e19c406d89910f76112c059863f2315024e3a087c9072e567c111819b0ef20c340ea400d943e0034458855f048900360df82870b7216b400686fb1162286436e80931cde064c4a381df089e1ecc2be83e107ca1d8449488e10e0206b49c689e683bf0f8485e40939162286436e87b303be251c2be805106260f8c1f289fd1dae024c93f8a430e6a1d844978929123611dc7ad867b13ba25241a28980837f077c508836f105606fc4588a190dba16e42d6800d0df60efc4ba906e837f22c450c86dd07c20f949c688b10b7216b400686fb00a20f940df90c8850f1cd4122c0512fe907be399873111b9077e00686cf0b0e14da0dfca0d08ea5fd20c9c3e32181044e38083390e4d02063d0877880a300345058051010211ac1f083e5035a4e34bea8a190226064c8fe8a0483271cdc1df837512ea064c10c82151299064e36e87b306260f1c94f88750abe246c4278f5a810302044c840518326020450c8113133600344ca81bf1292007c1a585b705521b742dc85ad129e1bec01083df002a0f940288fb31f5e12c40a98f1a80a3020450c8113133600344ca81bf1292262c36e97e70e6e16e42d6894f0df60d2c189802107be00541f083e504fe01440a98531137e4e341a683011e6640f20c9ca11001a282cbea8a1902261ecc39b85b90b5a00344a786fb06960c4c010801f0b6e1b742b281bf0326252418082a9208a3ed41a6876103de24ca0dfc737043a5f220c9ca1902261ecc39b83b1001a0c4c1f083e5271a114c0df8851146628c40c981df144207bc435887911c619ec4eb894906ea23041a18359135209f498a41ef91ae16220efc3132fba119423189d712ba28d4b74867323c506fe1f083e5271a114c50c81130f661cdc2dc85ad001a253c37d83b107c61b740df8a3b0126290c495847510de42fc85b88e3089e) (ReplayFast.packedGroup 6 0x578c1d651cf814a54828b0c4c9277913be26384ee9ec328ac7b047138f9e0edc4b885530f5e458438951c98c7a16ea8e3c4870a112bce579962f1955470e2e79168a3771eec39551b58f7a1ecc6ce47698b961da451751b389c6488459351a3813e117a8d0c5c92c765afc3b8876b145d466e0718146a32f1c444a9518daf6644ba81ec5eb2e0528361dc87af141a40f28c5c63d12dd46260a4802286db1d141b6516b8f4245aa8c1cc8915da0cfc647517baca604ba8bbc7c728a545ce0b2812e8ac30c0c2b0435f8c720d7a8b5c63d22051d2e3a5953a8d671f1c35950db802e436a8b0c7cf076e15fc96b95fca2bb44bc988435f86be0a8a8a6c6cb237528b68a68a2d0351455e10f81d2a29f283c514514d8216040c1035149a2061eba172c3bd05ca0b9c02d82649f67005c7d950f9808643e28a2c23f0db544f619b8bf4a2731444b024265941e099281ec7450b753ece0078fb299734b5c38685ba952740f469b49838436260c3c38702864f32e468e8327162d2a1e5488a871526559c52f5129842e297a88fc565243528de2ca852b146d140e29985950a06081a7b0c6cb09c91a2e34592549df346a42254e8d9ec23a340be8ec69cfb4dbca894e779df239dc0be8e7ca22b287c8dd51119df239ea883c5ef0829440e387870b0b7544060be8b30a1eb25c4877c96b0aa943b61fa8022a1cf5e6c17250e38c6216ea86ed53d1abd436e00e816c946f081c2998a3702da287c27250d98d9616ea868c76b0ee21eba867c4ff0f5d43262318414a18f44bc29a50c582861dea861c6891296279415350c1835e56ca85fc31b2de942f6b4b85372ca6052427250b9aa7214d284fc41329f214048a48206a13b24ac4a780aa99e32e7c1bb8cf0a107420c84f90a90e3a427284fc71b0e42427a645cc8b066e2bd285bd1f7028142ae01585c1236935266a58d49174d42560598b96a10b0f341e781f72595420e828904d0e324122178c71b05e141be3bc87a1208b17e449b471389f61c4a821c36b0e9227e2820c09d089e0a8204dc09b01a10f6e1ec83db210540f6660833f164540de67983791a6d3ed62ea947492bf1f1c4af86b29ec305fc0bc8f60865308fc6d986cd065228f42dd4f41a0ea41b42628f4085370a6c4fcc23713f13ece00c89689f5f07f40fb81d49ea33ebc7a88b969f5f0dfc1be8bb297833ebc1bf837d17813ebe694838317350f5625e817b29b60f5444480070fe625e27c5cbaf06fa346a7afc0592e0a52fa7add4f106fa0dfc5af4f598b925b227abc76d145526ae38c84bb135653a27a7c5e11e9d3d5651585ba9ea30e0c68f4f4f8b8253d250cc6a514313d366468aef068a326a50cc60d0b921aac50c85ba9977348c65d833f1631048609080229e971d543ad8fec9e8f1894325c5c52d3e192a7a2c9370ee93d0e4b8854a9e6f5dc49b19501020d3cd6a8080d09e6740948068eef1756405a78dc96b0aa53c669b286189e2f25c42a74cd784f2335a782c0192c65280e1ed8a029daf04940b647338e662e5a737d61515e9334e691833719a5393e1cc8b7c9c870cc42f486109c771e942aa4e239faa06cc76e4a03811e188c2e18a028b3714ec2cd859d1bea440423d400991162294b85800908f9387e4978508900718c44014ddf86722c5a63dcfcd1ed63f6411585e51fb631ec7ea4d85a0361d548104c85868a2c9231bcc851a3115362a6854b8c6e10d2100c54b0401335e46f8084997f25c42aa49dd8eaa2772650cdb3045638b470c8e251c62169470e4c7b9f9e16947e8405187b201425d5c117036600b44f7880902812d0e35c8bbc93bb06cc016912891bf11b430c45a58b86188c1ed853b0d72237c2d2889911522772578c02d286650aa028c6b90b86023c016862300a129ae2178550917b18949f948578ad2156c5d5473983461af60cf80228a8b0dc43c145438ce659921b4d52f22ae5b8a1abc2f5070a0da2027c7390422148cb5188cf117a15141ed818f0a86234440c886311a6216c1d887bd293e52841ac83570d7a023c09a813305c24ea488188ad009e215c9c7955e94c7120cba24a578f92165a529c82b05d5294602f805b040d293e261920a949b13549de4a4b8b7e43d2178c5bf05e10d861b08206949300dcbc548cd898e23348c494d8948f07141034a4599920cfc596438b8e820e2c3bc4a438a4249f2520c0a5040d28fe39b837b2ea5200e16195808d8b172440196b68d871bec4de86c30d8a1aa435887ae937b5a2437d457f8afe26f24cac57f132917be2bf85ee87c315fc1f04a3d8afe5eea51dc57f2f8928e62bf97c2946f15fc9874a358afe57a2519c57f299928c62bf96fe945f15fcb6e4a2d8afe44e2365c57f0d9528ae2bf96f8945315fc86e4a278afe52e2511c57f29a51b362bf86cc906715fc41941cb8afe072a510c57f26bd20762bf881c943f15fc9bd49498afe252250cc57f25a9285e2bf91a2942315fc8834a0f8afe470a506c57f229d04762bf811c8f5f15fc3d742078afe081a505c7b32b2122fe107837325da22fa24ec57f0d961272504c57f132a1052002c009000a02da503c57f0ece1db432b91c30b75281638e918094071ae40284a018702491a4ffc18f2f8127f635d831b29da445488849fb822e5d724fcd5a30b7527de08a87e093eb171c8fc49f3951e29ac54f49df8ba2))) (q (q (ReplayFast.packedGroup 6 0x452c274954292d325a45ab808516fa0e6485a496996ae00e466b9453216a25a47e9901d23724de402a8057277a43547bb832b0f321e84136830906060bd4af897b716aa3f923d5d69b0f5525a60428b5700724ba466b9379002e006402a805708d6515c968919f2ca246e43d385091ed625a4a1c948527092d5ea7c91fd28a602149b580f726da2df415d879907320e141508b571dd2407c7f98f9b005e0ac49f587fb11120c3c188967b23212d5e01b8b56aa0f09b47b4cf691ede3c442298f7e947f306c5fc8c15147e2d62a7cd4531d9602147ec8edd1fa63f2c01785c507da00dc43f8083288a1f5c02c8f6b1f9a452c274846b233d53d61818ed8a9e315a45cb54eb8ace15945d95409a8124f9aa6dc7a70f461b5434354d39fda3c7c2638fdca99b450c9e15409a812448aa60cfe505663ba2244c4891e2d52fe1ba8bfaa97b3f6c78e84c71f9552e623783c3174d174e2e983f8a9634e8c37386b91f7952861c08ce8a93f5b84a4d8ff30982406a91bd2371fb5527609693c50526008aa4dc4bb096e3fd2a4cc1f903a1521e2d5866ca6774cec6275453a8a602145be83992d295216b4e96691fae1c647ed547d92960ba2a38cee1005a3c82a37c1b71fa93b2e95a8ecaa8db1864a35c6051fad26863df89a0a8a7514c30c8443010a03dc01b975f2d2a0aaca3591b91f963b747eb8f910b825212a35c5d52d2a00dc32d910321a9519612c85baa8b73f4476e8fcf1faa2eac78e5457a5d244e2a29c46d01095146311864aa87b1704a3883ee86cf0bd41b34f97811e3e5aa1ac1f503a1281e3328a0693ab14644ea499386fa264a4d9c4b3136526861a289a08043083c0105431842a50c2a10c2152841430623690c0919b00c446641138f7e044a4ddc4c31375114e2638452a80b00bca37495b8e22256a9f0d4051c1d1d163a293e0a8670afcae451b58f7646d28acc21122b1298e3a38a6294d70b047da41a5834a29aa1c5c7cb071527463de89d0941f08fc50744a5841a12929cac02927291a8e10586a28c17171c30540218af2008234cc7bb0d3150c63399786832308b40c854218a265baa917c7bb245d0a0e1be8282a1d30dec874541f89964f2262cd12f04b24c12561cc59158513c601884f091575044455955ea56724cc1974d319a62507a610c87f07dd300e13e863c959730846018345159534c69598341068e34c2a0fcc05184a0d145675415a2060cc2a09cd6d16660d1468f540f8a2259b2a06c5e90bd614dc29a892f0a1e121c03241298252081a4a3c341138a251aa02cdb304d636a29f9cb5918360e0460053f197420cf45bd513da6d65a640418535142e179caab81a897fb12142f34b57810601649684b5596ae2d525f4cbf717d20ce45fe4cc199822c8a4a3c341128e2c525afd13d15a92d5eb2a838106e62ffa5aacb5f16aa2d5a9f2c2fb06c94f8617e83669383270433f53d99ace2eb468c97c727b1245e3dc945b122d4f665d692a719f14f2e3658f16a77324bc28553b586e633fa9cbc67f23914e4e03d892b125e287c287538599360904666537b814a0aa296bca1f1471251e1b9927e8d7f1edc35f858e8cbb19743e38947126e4b5a9b8cadf18c6319c42e8c34809f15740275365821a04141034cb999721eba9acd35915b94d269a48c54a6bf318c0d68c4e987f0dec61f4c4d86e63132521c20b14854d66573837515b54d26ac18c82829705140a58022a67731a41c08b62878b1efc1e2518b8f42462a99ac5350e22561262cd33518b20d04572533586860d1c56e5333acae319a98fc6f3263d4cae11f8261141f36cc507531fab6e19fa98dcc4f2a2a318a95ad2b5162e0d0c5984ced99da0ddc5cd531587be3f9a42bcfe70aaa0f7e1ef8857176615746b05093983630542b48b5892d725ac2a84e3b83fe38ea845cf492136424c783908b175712b45d5530f83f602ac49940b5805e02d448a52ff8ba21bea8cdc569174d3306605833b1981289e513919a8c0f17049e58606a5df04740a952ed94561bea974c0392d094b9638685f8a5c324bc3c097030e12197a8e3c165238d2f2e5ae8b5306722d5a2acc55917954b567a8819b247d4b469b59640a1ab511486a52cd8b4e16c437d52cb814e25ac21a49b3805226ca964c4bb2d2119263aa8648a573148ca3552b5868e0d0468e526d8686350a5d1c5c509821d54b504b958c720a8a5c3d26d172a2e1c1bc8ba2a07b467c81e8616a56757fc58e52ad98021e0c60a529f980206b460a4f898542436c51a454599fe359c2a28d1e9d773e2475d826f214d4a6e181874aa48f0a8c15085a9002208f21aec35f248e0ee42f7924706ba282294acfe91d3e09bc7b652899f223f641578fc8a50f0c0c1974fa19dba3f641598fc89db33e849b88ed8a50714d47f24b9586e20dfc5ca527f938a2b0293ecee1055a3e52936c37d07060ddc67a524785460a842d795d4a47f48fc68f837919d148fe1bf837119fd488677682b32051486e7e48ddfa3da2cc46ef8afca42f0434084895526e948362728536a40f40847df967b13d947e64fe8fbea3db47b419b8345199947deb818266a3eb3e5477082b11ff147be2e085bd1ff13dc62ee85e30bc210547b851eb9f223f641588edca3cb2c74abf8d30a3c74e1459251df8722520253ac347067e29d2888d103065d39de73b9110a3b3) (ReplayFast.packedGroup 6 0x13c6188830b2ee246e47e58fb7232a13c478e469b8b6a1c2450682a685cb1a1435582e521b1138ea9c911b2e8e46e2172c6850d5618b43188a3d0e220b92037c06f2ce109961bf8371162901be271958109c61864b288265062201bc37b8e81161e33943728e8714d61a6c7b34e8d867a2bf2743ce9302fe05f47468e7705663a1a132d651161e01bc2718ce523721bdc74093e1105a0c44bc586e51f52003c8cf8f8d04be0994aa284831f4a0aec0fd81f503a22d2c7b44e81862a138e27196708d373a048e8869a89c7138c66a4e8182fe05f47468e81055e3a1a66ad0b509cd138e27183092ad9138e82c861900de2c3cb2891b919ca416c85a9073062e41d42718cd523662c9c7d293c50da650fc5358ebc89c70c5c85a91b909c64f148b4937f1d7545a62ea8a6b2d6e0dac0f983cca0eb0c5c2738cd523660e2c9e250738c32594482d8b0f00de339482c804119de1df475d814f19aa3a4e7d28e929d773394839852306762e0c673864707063aea839cfa526de3aec55f838316a1416eb288b0f00de186467291b91f1a55447d48fa520b5114e187830308a5416e9b78b309f1b148c19d8ccc9ecf2bf419e8b309d7b3e347b38ebc99ab147c66a50598c3201bc817c30f290a2d845984fa9ad7e47a46774f699d1a2ae47b44fa58c8e3e927d3cab124662ab27d2d53b067a2d42672cfa50a460cec6724fa5969a0cf45814f699d1a48ac532833d14b93bde881832c9de7173c8754b6182fe05f47414b3ba27609ac7b4469b82fe05f49188e7680e700ac039406f8d3601bc372c5d922d101be77b861916761b9403790b516c23c04a2b8ef29e0317042e290709def474434d8619167601bcb28967116961bdc82695471df91a6e37290b50d353a1601580311d093bce78e8fc91dba315e0d889e289e304542784b619dee411c159905a96771b940378b3a96972d845974b3ba16a0c4418186eb9e3a3f2c7ed89f51f6d1b960378b0f2ec242d418a830f0612010467786e51de61bac8178c570efa010411e85a9169659c2375c49f0a3a1bac59d86470efa2d4262bc04119de315a779cefd1e0239ec77b8ef30e324b22372c6e50dd60acc82884bb208d1b9681782b30dc933865978647166501be8ca90b5161e147c2919651062a0c3c184804122e208f4677902f0b521b9415782b31f4a01bc3be8b4b1676191c6c54b4b829e3e9a037ce7b1e023bdc0378ef296730494180406f80de53f2587d6510c3251ac59c8d311f5233845a38b490c0a0cf45808357161e5544ab58b4b26de0de418890a699c30d1c0bf817d06763a346cd8ce10c8e0d5c6cf8d09073a0e8cb3c8e869f530c5418783091f522d249b7877d2ad53ea61a3833b2ada338259cd46b0c32594485a8fa9168e2d24302907120b255ac839907516723eae37b84e69f53465430c90b528d6594418a8309008208f42d490751f52557437586e49f530c241878315093e053c372902f055e3e941598fa71cf63bf477b8f012b063bca7d3d79f28660aec7a84fa59d2e3ea47d38fab1f4a560e037966aa05f411c8288eb321065a448175075861e0c54a35877c8dcb4dbc75c905b0dca41d2aaecb3b0c8e5572a35c6192ca251acab98b49067a2c04a429581af1e467aab9c3471ac955b6897919eaa8f29ac1568fa8a8d71864b289547168e51ac5a45547aa8e33ba403c0710426201aab5cb470c8e2d2aaaecd870a42367a918ce81055a3a1a746ce8d24611bae83a84bb20b51b96b4786bb20611676375859d0dc95246a48813caaa7010411e518982a24622aa6cf0300e2148c54c554780824652aa2d127105a141c28485f52a890986bb3825f28f209840b49702aa7b19ccacb553b9606191c58351e581ce563a69bd55d23c933ceb3783cb2bf6366a2acc3c70aca15625d0cba119e60dec69b5531ac4a1af41b254878b6a521a937cd1d0c0a346a8b5d531082d411668f8d190ab6345a695cd131aa20e045d3489189d62242693d26f259d34961d3916a96375294822451596361454289851b164d145659085151a4d2c6e6958b1b0a4234925b9c6730ce22dca9a8d35124d5250e092894296cf2f0463a8c5307022d9a5d0cb93174154c641b85eea86b07eca1a4083810a0424041516b8cd65ac2678c7a722d5315e187928893db3fe47978fc513da40b2094c023024b04940944b6d96da33c462b55258676339a9fdc3bb27f5548634085f8aa3b0e7c0ec551797b6319c3028c64aa27174451e87670cd9543639f854b0895541e79084a91e4d53e67f98f290986406aa38c20125ad5016a028f90a8cb1dccb8654579fa63f2c25e8f1ca8a7262c1c393e6a88b0e7c1a840bb898a02ea9c2d471006200bc766537998b24e32132d40f22721e643d0826498c3318456f851b18cd4a863c492a0a2931c840be8ad2a27b07dc22f4f5d87764522786c341066a2c1a4b4cf0d03623d72041c083010a4db43cc83b7044a25a49bf91fd16fa0e1401b913c88a7541c7fb902b1e5a114c7e14cd5868e0cec66a4b5f96be3302974cdd91c1a4b4626389eca1ab0a44a324b57a44e46a43bf408392d2514c042808325d200e49bc944500aa2d5c8dc846b26692d5e9d39161277a127c21b8c7a8107021404191b908d614d4a9c80372889020e7ec8fcb0b8a3b74017808507da00dc43f8083288a1f5c02c8f6b1f9a)) (q (ReplayFast.packedGroup 6 0xcce01e809d28660ccc9d64cd5805e18949fa4cc188da1a4c15886252f264fd475a4bd984d22f640388e8d1e052f6654e8a7514c124865648c1514ee30645f29575124255f25d0c32d0656440c101862f261d2d76101930e95270e0c1be8a9296a72d7419f8b52906b20d48c74b09862e04944ac43619dae0d824f8c3dd022e4e52479cbd90f062f7233bc8f30ced19762b18d948c9718ec0548f4319710f561ea864b0cba1ab413d465d8a22335471b464b8c9609ecb1f464b87aa198c58482692ce2127c28893331f963a747b5864b061e0c4c954464ba33e0f543528b090c1a383c32e82692ce2127cbb88fc91a6e0dfc32589f096130f5428886631c6d27c6599837f1d66411c9548f8087ab144402f83d51611192e6b685231acd0f56288805f174234dc8cf95392ce2127c134823507aa192c4f843d59a6e59c4288805f04d211b432582ab1f963a747ec8fc925123e842e2837d010e0f540a78f1c9743144402f8b090a224bf4bb8830f062611b4aa884630d572ad435580b314c12c26118933293e30c3c7e58e9d1fb23dac78e85c51d0a0fbc02589f084cb099459183791611192e8f68afd06722cc202fc05f0c95207e7658fd28c9701bc7e98261af9e3b2a02fc4690c964e4440f806f233e59c413095450d0a12142438ba10a1a017c11c895097435d54416823b1741207e234864b272201bc40f8cc1066207d49b18eca99ab467ca9c8cc0903f192c40f4cc1af9e46e2608cc191592146c608464b88d2192a24ac6cb0929315e9368b188a27144c1a389c497833f647e58f471f212e8686a92288c9701bcbe78ecb1fa601bcb809671233e127c2e782390c2e3c4c81e896f0bd654e40fd820302d224bc9bb85070c96111426784d1086e02ac15e949d062d192e7e5869308c63f64155864b0c4a188c7e791231f212e4e1ef8fd4967b1a144bb4ac38b9a4e924e2c9c524fe2c8c1b98b148a272e4c5d04467808233ba037cfa50a2601bc8fe8ac319ca545c2338b3c96bf3af45ed4b3d95be313c6328c5d042a0f8a384ccc11e1a2d7a189d19516c20c4a289c7090a252b3653b8c01181a162460b47098e121ab430c47098e12144e03791fd0a263b2c7eb830f232a2b242348b4a8e1342d4566806f23fa3b2c3844acd80de47f428991c3216a1b94a428303205d2b2e18894848e13144cbb083110e112a8e53b80b316b127661c292468e9b18e43a648df982e191c60d4521981e2b242908c188a2701bc8c3851311be2a8c565806f13b22a8e03791871d96144c46f90b50dca52147ad8b310612465228ad7051d0d144e03791870a261454565806f0a2627668c389d88a2701bc8c38ecb00de144c28a8e9d216a1b942789485246e2a8a28ac4690c31144e03791870a2614542238acb9d9642d4677804118ad14565e0806f230e14544eccecb1f411456372877c8a275d845e0851313b21df2289c06f17821f248c393fb0a261d9c51186ad0c25144e5e0806f230e16e456591b90dee1bbc85a91c32f1e3a0424a851516c2144c55f837d16792b2e7e48fd923860acc76e45138a2a0d0c565851315992cf659e919d1da12f06037918719aa3ea485a85d52aa64164b3d84e7178141660379187216a1b947658c579f923f5c78e91951dba3f2ca2b85c118ad3ea666a86ad2ed9335603791871f52335485a831506125214817cecb1eb748dc7ed8fb71f965a4474e4cd59f5201bc8c38f5b205e42d466a967b17813d6e7ad8fe91e3e3f948a48fc8a05f01bc8c386e5256a3e825e0cbc11fca3a7c7e48fed0e3a2a8a7d4c6191f4b11a40374f8da982407a78cd23b2559390e2f5845e80df01bc5ed8e371ed2390c0378ebd2a2e419a75ecadf068e319a721ce371ed23af478c91c30b9e546430a85ed1c8659f275ece3700de3af27b4ce3700de11b475ed7931d510c4e7e983131e513aee3e092429d2751c41034e3780de4cca672d7931d392b4e51185ba80df42d40378ea91fa638dc6728e9322fe40741388ad31fa63f948e88ee9055a33bc2ea8f9b00220104a3a94811e5255443a08313036246e4ad88aaa9d273aa47e98e930c3240741388ad386220c3cb348f2906262b4a749d01f1d523f4c7f282af05663e6c774916d0dca4074b34827118313396672806f1eee3fcc7548fd311824072743d539082253142f98330961f1a3c5874e819e523ba47f9901f05663f941888303240d38de0378ea91fa6339480e827118323b2ca4283112ee133960378ea91fa65d842e78f2906263c4c7bb826b15910b961728ac8999b0cec1a38ccc967711b406f90c8961f03cc17542e597da0cfc60c406f80de11b41729651161e4ad4bb88311205d2c3eb38849f2ca242d474e8fd71f9655347818927290a222418886e5062a204478e83c30279114e18884528dd72a640598bac8d57298455a8b2d164a4d2c59944f1829e139a172d19f0dd645c400797612386173c85a806f09e238dc2f68f8324d2551489782e529e913c62e7953909e22cec3558b0f2372457c0fa903c96771c2476c979116c20c0c38e8b3b15a513c618884f12ee246e4a2b46eb80de1bac8cf4b0f8d5a1c22375c5cf1e2645c400897612386173c85a9539161e383ca2b919509e21c2437586a50d5618c4a40836319712c3ea9c84e32372491c51ec3852ee11c2676e91951fb21bac15983031f91) (q (ReplayFast.packedGroup 6 0x3b3e61281b7036a3b3a8b8c2e921ce07f48de516d87861cca8b4d6bf290e00323f0cf311f8e045479887e11ff53ce64b381d68cbb19742b4855d1b31309679c904b03663bd25f7cb5d065d2b3e6128bef067e2b3a639c63118e64a92635c7bb26492a065408c6b18a631c4b498588a2b70bec4bb51498ca218c463951478f9247c288dc24d2a71444e38d8a4aa1b316c4385959aa1ab20ac173c94b05cd1ea63cc87a8a19f440c4ae50c98f32590a71dc5b11c764f2a492cf9d124a402228ccbad1752146455a50c59dbe3c7c7f08fe717563f8a02dc82d0efe016a84ac7452a6209742dd4fbd8d721aec7de5075a0263cac2599026a0e7096c4a84fb19fbe3db47f189eb1f7124fe7e390191f463ec4807436d927e0b8c0fe836ca0cf164c3e9505b8026553a749c4fd09f63a4a759c5c123491b5636a93da994f14d4aab8eb28dab489c36a40efadae03bc079841285ff24fc17f8d9e8dab1b54b8285a7280d3256295933695e72bcc6538c9515e9329e579962f194d41663b3876d145d40f60fe845ea05f524403b4d9f90560b8a32ec65d1b3d3ea636a94789f4b1ef4393439384460e4a7b4c1d723564dea7adcd471fc93d467f88ffb09563fd27a3d6bd1e8712b4b614c27984e302c615836915a904a611f8db305b6093c14781289e4719ac4e34b9f87862e7a36ad2272e0a24fcb6282e28cb3196449b86d490af271c42b44a189423fc2746d5151a25201e60d8a9f166635144038d6a938f271c74694a106960dec4e345f19a3635ac1c08bae80b751e412f85f100b6117a520c36503f62902786cb510ad22afa471c67311c52e7e0d68b9f1daf2dccacb4ed1a36a1edc3e08da0931303b44c44ebd8e321672092c1251465339e3cd85f881031e640404cb58e024ffa5dfc7a90a152e0e5c18ce706f632d25dacb2116a20e0455f4b9b926e1de2538cbbf173629c42c48bb49d7313e424a4eb5adca2502759d58d0aa13a5eae584f69d1b4ed468f4e87938a2d544f9c07113e502d603880b499831e646604c05984e52fc6024e85a3e2273a73dc6050d393396302915a99ab06742a84bc797a2157c5e341938872064a660c7a10f4e32e2651d1131ec51ea63d087a70f5232e23a4d24b24490d9e3a4836698af49b4691834718ad2f2e1bb838319fd0cd619a8bca97830c545e04335a7e20d0c19a8b8297b34d245ec8d3307062e725ecc37f06fa2f424d4c21b13511bae35592490dd52a8e5518bda97830c3c3be41c39802306c60a8a7703862f6a5afc8cd1f6d298e3e390c4948350741b281fd00c928ee2b3947e814302845204a31802654424d9c71b0b7e26ca4f6cca304fe34124eccf51267525d62608755050924860a191468e9b13ec51d471381b2264a02fc46900bd1aae84a8a8e8d370d8c3a6467796c60dec6204561a91a138e4c5844a88173fb47f583d58eaa3f9a154c1690815006e10d801a80bf017c15483d508a708c476543d5af9e017a199c09923450a1633b83f080bf0aa402f827b1ed23b2c29a97712a72114c172405f8d5a0aa402f860d06661ac43548561299e09a415483d508da138c29b85352a72377c1db97712d5a4d8c97e836f061e07d49c2869b22761aac51882850b750fae3898f2e850b13a424f8a6307d629845988b2d16560a1455a46ab861e0edc24f846d09fe1ebc4ba83030622118c4f686ab02f21c4e78a82b11d991a6ea29844a87d71a6c3eb887f07d63a840bc8f208d371a6c0bc8e8f22963a8a34dcf1122963c8a271cee9203e3fcc7548f77005e0acc2e284e28667017c15483330ac331bc9b885612ee10cce154805f299e0ccc354803d0c1a0f54236869b0a6a54e46ef977125fa55441878311038e1c4c23183df0d563aac0bc8f2a8d373e6c80f82af1fca192e1878311062659ec2738b26866700f4236943325fa377c19981631679138e02589111fca222418787f3062601da02fc2a908da017c7658b5f2e0214d4bb883852a72138c17282a317b2470c89d42a98552483c13d846d0d263f2c74e8f6b1fae29dc564806b2f410aa635682a88c773b747c882ad1f910aa6154827b241e0f54490929e85531a4c34d82ab13b20f541548fd30a6e127c15e8cc085530f5434d89d91fa614d429b86a90d62173c1668463178202a49f4863b086a192c4b795572efa17ac154929d0a1d2f061ea869b05563f4c29b849f0d262f02205c0f108152f067e58e9d1fb250ec7e749d987aa3f4c34d86930a6e127c15582bf17811a6e49083d513b20dbc98d89d90d521ac434d83d51fa63f2c7078f6b1fb23b7429b85351d66127c274932f2df646449758fcc93b31a6c7d089d907aa3f4c29a953926e127662368ce48d371a6c181830f06223f2c7ec8fb71fb63a1435d89ad1fa91a6e8e194cf0c1a0f5435886a91fa614d4a9c937109d24a24707809d0d3616ec7438639219d24864ec920f04f61f3c8af81f722360f5434989211f963dacbd18fd6924311b44904cc19f963f6476e8cd51f212766be783d51fa614d4a9c8537093e1aa43e7915f03ee446cbb883b71d1a3acc9b887cf22be07dc88d977108da5e4c75a8eb91cf600bc66089d91d2d3ace27491eb06be433c7434e8d8f9e118c1ea8fd30a6a13a48af822108da037c8d88e879f963a747b58fd91f9a4bacb234e81abe6346271bca9d068a29826cac0b30e65) (ReplayFast.packedGroup 6 0x31746278a7f0b1231924eac77d28be112a175c7c90cae1994a4082eb04a23d545cd48efa7624b6ca05471f8f9e480a352cab90cba148c329c33f16fd18ae4aa8082891b1f1c2e587670ca61a947ab8ad28287172c3d7814325d9067e99796fa81d7067c87385d511de252c37787a30f361de42ea819f21ce23bc4a5868527024cbc223871f05c603ac246862b13aa42d2315c30f0baa0c0c1ce894b0dde24142ea862b1dee46e44ead63104f524167ea8f1d1dba3f2c7db89051fb51236377830307520e74187836f0d6a18fca648037091a110c2378a7115022a540598eed1de23b743058ee08e3f067c87386850d1a18ac153801119de5404b1d827a86db0c4c593419f8baa067c01b80450e3e0c0c1c8805f14d60db238fc19f046a011401b805f210a111c02083c303b25ddc8dc861905ff462c7eb419f8baa067c3cd87a3129623bc377871e833f175417f8cef077a25dc174819f19d6080c9c58a6b14320c3c09789d50cbe1abc36549d592ee175417f8ceb033e33bc9c58a6b0c1a275250cc5d505fe18c44bb819f271629ac50c89d5a0b609ea477c6852b651646524806e83db07ac0f281ed02e515060ae85410f6e148c10b859111a622cc27b891b115e1bfca7d946913aa4e0c381806b0b7e500c08b88ee8a83148c038834725250d4e35d8115216d065610a851b0dfe0d149ff4185810601ba04ac3450f761bfc28d867301b2084c1da815d0af625149a6887510f221c440988b303e223840c28b81012a150408c835300d201ac0ca4eb5868a3ad297dc07901054bae1db83bb23714ba6b318928a59311b468d52a988da358a4b7d7690b9258ec4b79742a0c70d147e94c3998722b8a82bc6f7116126f62e589bc932f5da44cb5053a0a6415c83184a320c94a7687980faa4ff0214037497b890625ec2cb87a12ae149b613a827900bd49a654e80b3176101862808060a49713e49725247878646aa921c4090a1940be014902ea4772ebc5378ba50b122e5a91bc5a1287948c60ec84e72971481ebc995171d592e6e3e48665173547c61119372a3db16545288a36a3d3546408780e71469038669f80e1192d46aeb2c8bb0a293140429a4b6d8f325ed25b2cb6d171e5fac5b24a27aa3253fc10f8a2729dd426e4ec91492bc13d2626b844a8c730a9415086392a053c1e31c82a498fb43948d58a34973f0f0c5cf8b9d179a2dcc12249699e0e31f44b44f079e923c1c0d9909aa3c34d44b1151bd9a320df45d64fdf8ee21dac7ef48dd976234746af88dd1ad905b668d8baf1aba23746b5406180c205b2675c01d05f652025d4c52b0da51b6e6338c35189e1b6c56f4b9997622ea428d8ab4971708bc2f085a496cb2d946758b8b06e22e62675c37706fa33aa8dad59d2d7e32fa24ec4fd0939445627e911498b71d647a5902c8d9b40943ab90268d371b3434d87ae987f30fc62d4ee5804e00b47414cc79daa3b94773822b0b492ca62e185bd20552c6e3ba91dd16352bf68da844a82c3331c594816115f946ee3129648a36b22c42a587748eef1e6c3d18776a36747848dd51a59abe18146ae51a39c1e4ba4718519d84e23f2a8cac66b08964f9cbdf518f811e5c2a8c5cb59176218145d74e8d9d1a352a898c335177544a66898cc50672353a81cd04b20723e1485282f121410f966898d4b1a9e35341f28d38866b159c19a4c519a361e0c6b14c439ace1e0c68f4b6598a22d941b98c42a227317c6498cf71a9a48cc6a850c3975a1e0c5cb509d8f52143a835d09d1d5d3dfe74f8f6d00963f7474f976b1fd11d162c287449ceb1e7c9804e018b8638025e5c8df17b501ce039802b1ce915762ae92fa971331cca3a46778cee2f2c5d98379171119de33b8c689e7f3dfc60a4efd9a3234fc64b8bad1ab6444c6b34b0fa6220bac587960099c7171c898412ba1864a7a053c12b014d15263d087972a25029e053854913d1336e8358f3f03663bf25bfcce316fe158c66d511381c200823a3d21923520a9c3a3854ea1873dfc0d6926e8e8b1d142dd40bb8b8602ea5b5cb6916d53dfeb3f8d62963b1a54aac486d90da3dfa548c86d163a084c548509f9fce409c8128fc1136a3e7258ec86d1efe2c725e2c7b70b212f0e5e2855b1785427674a8e9f1d6226d474d504d803a121c9dc50438b820fa27efc657197139c6b168e709eff086c8944f6f9efe3dbc76a97591ee93e0680790270a76406258cc4c10952406252cca5915652bfe57f8b189aeb15dc2bd857d1ae9339e7b689eb1fbd0f4e3cc8ce684bb09741e94ef5a09a411c77a97a31f011af61b2941d0d793cde49f8fec99a7404c257902693e727cc4e24c8f991e334a768c26d222532f6067951c98e31f243bc49b5855e26d262cc3452841314e2c38ed08a9b029c2a64a2d80b2427a18ec3b10639057e3e0815e8a07140c29b43279bbe0c9a085c10b145930de03d909c8edf1e9c8c547698ede1da2603d0c32bd5169625585a485370a6c8214bd588da3cda361c5cb0d85167e1ec859e92e717444b94bc798b254e25ddccbd180d15665dd8559178d2dae6418c790ac62daa5e7d2a5071651d25e4d25d0e7e4c9ca40465d8cba2f3c5ea855b179130be5ae941495c32b8461b8c2f18a650c46384c8f868a570a645cc8b191d2d4e1e797b107992aae5a98aaaa207440c5f74b8d86e22e328bfd5ab2b65)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102c6b6490f80fa026ca19836504ea5da477b86772435215ea4288dc8e13047c0e2830f062a0c2403e8445263a027c01d809b28660d94384977124da111c3be96b510ad1c26223811f062a0714187830900fa08dc98e809f013200ec04d943306ca1df423886cd0e1219dc8418d6c8e1319dc8418cfd1aca2adc58c8bb08d9b5694721861080fb01f403746bd823e0714251d5d92639113e9ed91f6838b071408f8309061e1af4227904109460c542239709029e4ef48d3949f081634146948c7506e2243a251c14f038a0c24187811f062a1c24bb08275222e49b425186cd132e207604985368d9b5c2436644a3828a07240e2879f00762594251881d1b3d1b368d39041089e26d4205c40b18b61b324dac9b51fba3fb47f3890f098231d24dad23f18d1243e7c98fdd1fda3f9c26089ec8e134dfc38447cd99ba2d12384c3090076051406080230f3e07140e48a5102ce047c384830f0d7a113c820831504f647448dc97090f9a3f220b3c16706551f3613d920f1fb23e441578bd68e1307140a281c90f3e03044a4426584ca4d6235ec11f03921e7c0e2814506120c3c01d84a30182008a251ca5127025d8c4bb44a18f2e43ba20cd04d0f421e9c31e87a8823f08c408f43d59fce3f041a68f9c867b0cf42508ff2867b12a425a901086773f247f18fe51fba3db47f484a30bc61c8475941638b8a005208fc16300760b1c15f823b0612047c19e80cf0676020c7e48e9d0d7a3a1a0b1c03b058e0afc11d8309023e0cf4067833b01060c5420c82cb07aa058c35e89c516aa27cc1a08e9b1d2a0d3467a46bd858e0b2c18a8309023e00ec50c80c32565058e06782ab0d7a020c01d80ad02a6058c87587cc8d7b3fb47f585c31f721aec7c9849f121e1ba21eac03b058e0afc11d8309023e0cf4067833b062a0b2c3a783d4867b161484a9776867730741e685af03ea444208fc30901060c5420c82bf05960b1c056811f26fe461caa88a2516a61af438489b506760d1c19e8aaf160629745808a4115d10cee19d8af514ca2d3455f8b49148315a4a55433b86762a245c191fe936b2aac5678569148226d46148a7d29562f9a520cac515a252ac52d49b5867e29d45f194ab17e11c263848ad517ea0cfc61547098e1254945a84709868e0cf458346bd9f923f6c7ec838d0eae2c545ff8a8d196e342cabb8d0e823f033c184823b062a106415f82cb058e4d54041803b0d7a1c247e48e9d1fb63e447ec8fb7136a127c0a9811f27ca3a1a35ec083007602b41ea86bd0e8a006452091b9240a1f321eac2ab00763d2c24f9619033210fc79b8c090eae0f527a5c08320d6427c7a58e871fd530761e78b5306121e64acd48bd871a22f2604d0170956409245ecfb71fb63e447ec8fd10b8622f23e6ce9f1f923fa47f682710e3630a46048a7d0f8649ecbb98be7244e307220cc23104760c541638309057e0b2cbb8803b01861f3420c8f132722257c23492b32c8246e48258d1f035a359a3e6c083088a017a3d2c7cd24211e7e71280ad088a369c18a87a50f3e0c3c3bc8e0f1bae36cc1dc83bb1c6238346fe8e1106360d343ac8cb697d736cc1dc83bb076e3834708831b2b4e2faa827d1d71c21412e902905120961d548274cdd9b320cfc66e50b789ae4ef282cc1b5241112362e8848d20b12ade6b68ab71ad13e262368ce115bd3dbe7b784c3097a406a7b7cf29096a3caa7abc08f276522ae189948516922c845a689d3166d028631880a1054d1ce629d88aa86c33e24749873906c25ea27aac7392359274e33889d29ea3085cbf542f985f24362749d0db01411b4635c949686731f0c1d783390e021b444284e85847e54e2660ccc10a0d294e00e80110532294a73ac5d709aa00fa669c5eb17f7172c3084bf783622d8a5cdc6191e26017a45ac0352d1913d613b8082811722d40f8808b09e92dfe318934f2b0d2c6639b837b2f792c3e92b885095c3023ca7292db25852b4e5fb81ad17f52a06118808294e354bc29195ac949303f44cf8a9094331e64c034a1183fe52621d5c3ab019e6024b5d49d588da3c4c042805e8aeb59c4b0f4573961e1dfa287c2312371024e2b9944107521df449f8093288216541d481d50ae64b7cadc81d90f9203344b3877b03fa39d43be97db2a963a4c2ba850e927f1bdc29945758dee1bd4299840f126d15ce1d4809305d7111c0ec4093812610e4175454d88c2448a175c0930876024ca2085950f920ea40eb877b08c215320e7d48b07dd06667a88b1919a5065e7ec8edd280a3f2a049c093075651040cb80cf13a9065e335809281eb14549c64093aa7e51042ca87c90e9e06ac049846901ea15cc1d490df03ae43944ea81ff0332065c31f84430cae1994a408575062a119c18495ab029e46bc86782eb15c23d440e7893f095e130480945758f92510426693a11d0915cea9f80f5288216542b981ff061e075a2b9c3152a7e03d4a2085950f92161c3a781ab00825c242218467061e195c134814f0612437cad58b9b23e23ce496b85dd008e095c7b7863b039e49f42ba85731dd65d6481345759dce0ab47cc4573895215d446188c710522214125831b1f8e21bc76d41cf9f723f847ee8fe30ae63f9a07ac46b08c2073c22380c11cea1df496f93a1143200ec497850f14220174207896501e928660e7844728821df426c85328b13) (ReplayFast.packedGroup 6 0x714151938d033209448dc96c082c34eec31886650f521f243b387af13be049c2958093230e1bbc503894b269e0a94952898b18e623fca5195d9041e45b4a2d40ef8cca049c077828712960584376853282c303bc143868f05ba1e8c3e486650126049c030863104fa18fc3bc8443087216541b7853317920adc12f95bb02c10ade3e48844850f03bc3d187c90cca024c09380610c6209f431f846117c224fc5e7877906de200c0b040ef8f92199409393bb0c6203bc15292a50e823d742ca8e9281df199409393bb050e165407782db056e1d0449b948104b23a4a15bc4430f92199409393bb0c621de43d78f5d239e47b428140ef850e03bc09487c90cca5e6c1c8906e850f24fc09340a18f9219949dd86311972296c97287410a021654050425f8f92024c030863104fa18fc0e28161041f2ea48ba41c5a77618c45f086cb0b76283c3a080a120c212720b0d23b0302058477b8dde8303082c106820f14bd05862c4923b056e210443b81c5050e346a094c7c9277606047ac816102521e8c87341298f92097a093c12703ee29ac3e4812903023d649dd933104bf19945174181a7764a940b0c741144658ea094c12703e629ac11481f5044619943e4844308c210e45e481610c62018403793bb046a0604151825f02520c5418787790e761f6212fcbe104f506063a083912e921de20b0c01d19d64e2ca40412980de433c3e4874f1f56377c51c8bbf20a6058454a8d4d174e344c87e8d38824f295c7da406188d6018416085d528ea049c8ef81af0ee21dac31891cf27763f7c7ae90db26c9049e03082c10baa51d421c8a5d22fe18c422393bb024e14bc1514127810601e403d8081021a4dcc9718cd723ca1d044ab938b2bbe568c4a1936506c216ec13983090bf245b4282945a80c301843328a6a80c30b04030812728ea2974094934f18e6110c1849230825318c4160806100de479408e81f5219e087c0f9812728ea4b8c52e818104a2438cad184652e0a5784040940f1bbe4122093c631058247940308a5d0c7e0dbc09385d528ea43043b5877107225e6c2328a0f1cae0c3c4554127844a0476223810e80c311ac03080e7077a29743188a6b04be020c03d8079021a049c16e8251023a199c4a88129058a287c32c411d858629ac12f8083024e4d8455d806105ba110c223874f01ce0ef42888a5d0c6218fc2328f5f0cca0b1417e853521a2047427e8b651fc63b7c7ee97591fd914be04182ff84e6060212fc44714d60184073951904be1754232818105fb18c41289705001a14dc29a848521390a660958fd684bf29ac223812729fe01840ed82c305821754677846700225204b6483912ad20f0c8dc82fe824f29ac0c08060823b043407383bd0532255c495939326ca049c08e852e81d319cc97a406194d619ac952839101d2199431882a526d6297495280a5003a4eec63995ab08d614d44ad82fd0b7609cc29a8cd725ca01849b242279d9e309477d81b11e7903a6952839118e60c2452e95ab05864d3c9dd898b0c62563c952838b14fa089c2218b7f03ea25bc29a853715760a9400b851101ee18fc272916d09f2121407486650b76492c12f8269173e0f0c7e58e9d1f9a42ac76b8bac92df14d429b8abb0a2218fc2fd85c9234225bc36684cd22da2e7a113c22716fd29f69528631054a0294ab442c58f5214d2161c631058a0b0c8e780c922ae11ac0a78536858b29f410f8631058a03249b942c581ce0ef410f82c5018e0a3c041892b023a4df253eca7d05860e3c9524a7da69e087c3188f6894eb48649f3896a94bb29ac2e8863114ba1bbc2dd4a5d8cd617442d8876d0ece283c52e89df06162e22532c27b00dd2976073947c94b7199449b8cb8949305ac388962101052536073894c9483142c28485f3082928de1348082944b14d48cf8fd2943328643de87bf1a3128666b287c51a3927ce10d928d149127b6382827a936b012c01585c529be09bc2f1887f2f42542400a930710521a5c10995292845243e2e796c8917b09c4390817f236d215e13980828fb343544bb825121c5101602687d908091ce69ee8dd88ca719743298ab88d7b4ef49364329a25e0ca4a9c436585920b045a942678d8e44520e2d2591a2234745478671023f036c6354099925e427203ed4db08bd00ee08f81c5263a027c06f803b0f3e01f4b468a3102a625ac26b809901360c24187831504ce0d942e7976124da09d4bb48ef7146d0d968c3809f013250cc1b280df2bc2111c295849f06ca1df42c98a3722d60c6442b90a1211e40ec39c909684cf047c0e2931d007601f4b468309061e0c5413386bc90af243c86983e910fe222c4da88bd10ae40d24dacfad2132424485990a4921f420483b907b20fe40cc83c8b8b20f9215e1f4888511ce1aec42b86e8917b0fa444288e70d725a0c42bc60b20951af604f80df12d6026404d943306ca14d489786bd08e2111c3be88570cee0f7c81c48578b9e1b32384c71b13cd1af6238805b046e536c36a845e84cf1af408f81c5263a027c06f803b00fa5a34518815312d6135c04c943306120c3c18a8535225e1c2402f92292ee2099c2ee8ddf11791c2633097711bbe2e4a35ec11f038a00ec79a407d823e0714187831506121af403e8237263a027c01d870910ae111cb58485788d208a404d80ad121e215ca4291b512cb)) (q (ReplayFast.packedGroup 6 0xf5e75781791e5d0f069378c0080e705ec03943bd8416558a1ddc3452c390ee6b82827a876f15a45004337866e245a1b1c7331f410d3693685cf17350c06185959e84db28dc136920f04e209ac7bd426d9d1e3ab4136920e85e30d8c5ca42d1aa2e462c0598aa30fb249a215cca4f243a2ef2145c3b511c50a067579029205a405c4d98f2e840b4be4a5a41ff82f206cc09e41f9991e2bfc59b41d187b244fa0c0c18114da296205cc0b91c1d05f60d988ee817302e40fc8dd8817302e40be8e2919ae36a40e88e311b660eec88b83091c42383438e817f06362c120fcc0b902fa38a466b8da903a238c46d9817925d608c40fc81ff0e3a38848b093bd1c3a127c4f841ff82fa38a497583bb076e335c1188da902f236cc1dc8b0516260c6c70883031c1907e61dd83b7187636cc11f83b9040a0ef404494d71bfa4f041408e6e83a305f471480b91b660ee41dd83b7008a335c18593f71b523834710817f27fa0c6c57d8af904620c447a983711c2105f60be8e0d061605f470683091bb24f1c70e8db30bc602e471885bf0e361b442598913101e0c0c708942f1b7a10fc2248ca082fb02e40be92f302fa1e7c6d9831b04da02e41dc81f903fe0eec1db8e310e362fcc18793bd046238449ba91d682fb36cc18d80b91bb207440be8e3113fa127c9de41d19bb20a2c6d9417d81720eec9d38e210e4205f458240b99b660ee40fc81ff07760edc70980b91c1e07446d38dbd1c1a1e7c6eb831b1bb237f415c83d71c620c44708834d195a08c4618837d03aa2de215cc08303a236f43cf8dd91b66383c6d38e0d063602e4145c26d0bf608fc1dd827b158e36a20e8c2f11c620c546d98e0f05e238c418582d1015a02e413681f903fe0c440e882b905150bc6709802f1c1e02e42e08db305e23b4470688ed278e0c24443873907dd0b4670780b91b660aac1808e3105a20bc41848e0c860302b47078db3077207e40ff83bb076e0c2c18883151c1a0744708867d06362dec1b88b7885a337640568e0f0172384c6d983b903f207fc1db8e310e36131c4fe8e0d06060744827428b815a07e40ff875082c71c047d240b98516177c7098db307720eec1de8e291c2237f49f38e1901724a949df82a3054238b46de85b5003a0c0470681630636383a0b1c2b307720eec1db8c3118660dcc1ba8ae081730ef41dc93e71c3238447098db30556058c3cf8dbd005e023c16881ab01721fd43fd884d111623e41848def1c1a383c716831b0c465c2c884955f0a7238c49d08e1c85a3058c7078cd727c20c2415cc23117d5058e15c8cd71c1e37646d493e102f236cc6d4804b1c22384c1dc83b7138a19ac0b18e2c8573033c508428b8bbe0ee40fc81ff076e0a2c30f8e291c2238b415c82cb03a23c8a15cce111bb2383c1dc83bb076e53246d481792782596c1e08753187636cc1688e11077207e40ff82ad05720754558475387720ef456b837115d5187e2ef83091b660ee41dd8e111c1a0d34707831b195d0a2e13e85df0c7e187c3cf8ed9062a0c247088e31051638323a8c1d116c619f64208dd88c3f177c6ec8e110c3e38349e38da7061638748968e308c3f384470985c5022a416471245df861e0c0c709831123450f5e26389fc86b3045409c42d389f24fe2137c7a9277108be26385c7283503761378a4a8093170c35d802910da44acb1b87530ea221fc444888110220122048c5c520b1012646689f504162134a7b818d29da1aec08a822f098e00c41eb893b01ba0d643128827009224e42ef88148093012404887d481bb1c041d9815b022a08bc01883d710ce21ac432885b123607c447294932ab603742ef86950c3e0b4c33e4947897e05ec014858492870acc311808f22124b6c856493f8896118c8914939aef6248caad48ff8f1a4ae2458c5c30b0922ae94a8f7e90db338ca6c4845a68229ba420c1b11c2118262e0860890071aec7e147d98c0a2a6a3a6c5c10d761d64260874c85171d5c2e18625281623c4886884d0d760a2a3a6c6e923f6249a386c1e511a2206497846ed95be2bbc5928b33156a2664585466f842e191cbf54667a34a304a32ccc0d159259447a88c148c5339ec49c8be485b319cc16c431f8f760c7a21ece9d1f963f347eb971729bd0fe604193a71e62335c79685bf28ba3c9c35c83f91e56127c1398f110456178c32c8f2f087a11247928ecd001618a478a8061058203aca8092528cb3169421b8f248b0b045435d94588ae705e409c452fa42e020a282c0f30ae5140e009904c8a0319ac5e442878b620a1a279c6ad14c512763e488b0891300e496043618e1a490a1a7c52b12f50c76548858710d901862368060839307243cf8a4685fb0d3c18e415f8436057a16ed15519e50b6e3a6914c85871d9ca8642b7877e251a143c5ab0911097e9bc9538841f11b403085850ca219b2039c4bd0b8a5a2c03941c599464f0a0b0c19d25324a5c213846108c635ac3d18cd50916358c3db846508e6120c0b08a9b1aaa117c10d83fb09e62cba0b0c1f7029a2622093c0cf2889047e28a933c81df5ad43e387750dda25b2050c0ef0cca024c09380610c7e14ac0b0844308c21654050866f22fe0b7c27e8199152a353469c8ba71a9e047c62f40a182c210e45e481270b2a1184221852b02521f2433293bb00c218c465c8fdf14b602843a091872e0a) (ReplayFast.packedGroup 6 0x9de50b91788113110c4378e3308720d6c2b684471b8a02246f18e4d2e46226c44b88a9111a09dc72484ab2e5509de2ea84111c8a15f42bd93d508020ffc8a58e51009a17746fb86ad0c2a09dc6d64411824613348df84f90b6216ac208849708b638ec2c9852c90df0d6c71985c727a6111c6df456d86b6110c4fa84471c66175470a85c7083a22546e68dcf0a4a3744356856d29d253246d145258af615dc38c8525116e410a20ec4bb2e690d6e04484430872111c7198dc91c8e379c72f886f0eb20c3c71f4089888610e44fa84471c6615e42bb808906b6391c2638a2886b738cc22389f50872110c0448a2d0b7e289c5178a2d0b7e02245138a2a869715e42bb971e811315f42bc85771b8a3724263912b1b9e21fc442884d1116231c04b841f083a15bc6dd80890c3a06d41538dc306960d6ca7b8dc0945b28cc5168dc51b9237442e486ad2256373c2b6c87f110a222c46380970ada36ec3a79474945b28cc2bc8577145a391c514d12b1cbe28a44424a33898e28be2628e4c945b28ac2e38894945715e42bb97232e663932514c1b32e61289e263889490df15e42bb886f0982582a44ad723112a539a475c5c729b2460444085a111d5288e38e852493eb111c71982c11b7e37fc2218e1513ea28462608e2693eb171c4fa8a10943f536450bd14327a9284621c8e1a93eb5cdca73456d8af215dc2b6495f8982131c6f6494b8afa15ecb88468da2523f4a344d4c3250e07621f2c08d1f2d0d4642895c708a90bfe10c96cc85c7084c059818d06ee03ec0bc81b8849f0e9c279895e817b02f4607846d13ea11ac1df846507c902f64fa8c93046202f412782e3138633142368d4d164e250443a891b10b61f0c36b8d4f271e4c0c92642e3849e317c17183111f910b8e1bf82ff1aa102f61188c9313ea11ac05e83bf049e59c4746424f877e270c89440bd877e0dbc05e979905c61a343448b67049e066c4fc424f93860efc2358350817b0dbc073824f1422087c4a58011017a3ce24a5c21f0296252a508c36f077e2d9cbfe80610ef91dde1df969306fa2e32171c0e72f320b8c03087769413191c1bf9234940f191c91649f59a260aec6494075a84e013403a41d183a21bdc9de47d5a0ea27d479384ab1e610d7e61d82599b2a4f7a0e8c7c9088611143ea82591402176c23595d3216a1dd439d873d0efa0e447a294a50e9e0c0c30f835f03a2281c13d41d18bba074230fc2510c3d281e2448b1a83a317dc0e847d588d2111422185db0c2217ac2f685dd0f921f543a095a52ba25da412c8a012ba61d3c3be83030c3e0d7c0e8c1d11bbe47aa0e8cc3b03a1096650085db08c2111421b84430efa1f243ba91dd294a3d1412c85ed06060cb22cbc5c32d0509663e4928703ea05aca6285970a6617e41fa825906be2d72500c66b26a907467ed8fd91f223f347db85c30d7608b431281d093eb41d425684c5203127c6798871b1e5902e605c8b3884cf02e413349df81724bba246c0b90919266605c8cc0828702e40a14995817231f2361c0b90d8525ee05c91e892df02e4513469b81721a6a4a8c0b91d71049605c812485b702e416d4495817212524a5c0b91611252605c914c8a9302e42a4493b8172434249cc0b919711da605c8768821702e4085491781723d82476c0b92341238e05c910691bf02e48a7486d81722942435c0b91459217e05c8a08908302e44ca45ef817217ba1f0c0b907c120ce05c8a38902b02e451a47d9817228ca3eac0b9145d1b2e05c86ca8f5f02e4515479f817228a232cc0b91445072e05c81ca8c5302e450f455d817225222acc0b9142d14c605c919888a302e43d742078172081a20bc18f0ab90f1e26589bc877b02e42c9873f093a288c5fd4389a68e120cb3b4351a47e1cb40eacc3b26bd05362ac8cb1078e360c2b48d80824f3cfc6298c1b182e30640a683bd14ee086c32c8221024e2fe41c481d522fa234c46a841710b623f446f94a90d3e18a43c68789181a1afc1ab80f30dae1b7438d8bed1442303c0aa814f08a20c920eac389033608842b281d5029e303a093c6591e7e0ef453b821b029a306c09380ad06a259445e24351982e3cfc46888fb2f5a545c298839b0ab60d44609477f829e32f232cc3bd14ee053460c8c1718363cfc62985772316424c92792b1119e234447d841717f20ec439b837b27321d8438a8b1c882f2f6c4d389a524e60e1c0af8be4877b053460c8c1718363cfc62985772ca22b2420b918b22b2234c467881312360aec5f286730cb20e141ab8bed05ca217c38090fb077a199e17686d702620c5a32ccc1b17f228fc38a939c882f053420b8bdb073e2df220bcc1711be119432c414d9802306479f83691591049e60c8c1b1e7e049c60083752a362b22093cf3f18361d4c8c58c17029a2f949198bdb073e049c333855b29562df453b414d9e7e306c3a9918b029a03245b8414d9e7e306c3a9918b044229dc23897ad017203cc79f821b18361d4c8c587372a2e237c1bc9389223e304c6078427033a33540a6877f040e26542418833082e452460880c12d7e3c3a3a9c56904224ac48b1978489c74eb4271475189aa4a8a39cd26918cd19f633e8c648da3529c77c467d81662eba30fd6fd28f917d61e18ed916c5177e05c8a0688932e1c22444b384e603aa224cb63189a30fa12ec5f504b9))) (q (q (ReplayFast.packedGroup 6 0x21fc4448d01114a1fec6be800527d643a423e81b31bd10cde2be857703c611945db81b7166a31b407b80971b7e072401780890dae1e2c0f487850872018433583e51afe02dc35187f50c2a222cb91842484ef078c0e483e7011215ec2bb8471084e112c13b8b6318ee15240db854f060e1b1c241877325fd09de238842704ee078c2bb8399060e06dc5d64307812e07241f38dbf1c7e3c7c6f083ff1c8106de04b8dbf036206dc6f6427783c607241f387910afa15dc13b8c6d18fe3154541925f084e2e3c225863f2da50b4e04b82d31b7d09de13b842708e10b4e6f981b31cd909de0f181c907ce022436b878b0f0a15dc225925d0c7e19acb0d827705a63674697875f126a21ec95b42d38f2249c404486d70f221e2c3c285771a661d7c89b893084ef1e442bb8a73179a5b4c5ce41e39b7e072401780890356078c23182770ba210e4169819d236a0aac1838e1a85a7022413b809703b21dcc1b7863f03c6118c23286d70f221e2c2bc87850aee364c5548d972da61d7c69689312a3a23f4a548c7884ef078c0e483e70af215dc208844a83c715e42bb857d1af206746ba809703920f9c04486d70f1e078c0ec81d306de2cd41108d2104ee120c26f85111afa0d14a0b42778aee15f42bc8d79012e0cdc0ec84391aea07240448d71096e13d46f684a9096a37a46f5849105a637941d482770d8637c227ac5770afa35c42bc8d79012e07646ba81c90112130c25e84b11cca39a424882d30752395436182771cd512de04b81c91be6130c73643378af215dc2be8d79033a35d404b81c907ce022436b878b03c654fc6bf844b03b2074c31f836f166a0884ba68d21066e3342200c4bd1cb90d3e1a78799080111de28390c90a110d6e2be857b06b509de6df81c9005e09da204c4091be510962bc85771cbe379cb908e5a881339b41ff8e6288031e5c1c44361895a5c720e4c57d0af615dc0e48d5306b7118469d41cf833a11da0e4c1c9039e378c6df835b080239321adc1cf011215f42bc857706b60d846ad8d3f298e067422b840912e6112a1b0c1c908490d6e0e4857d0af20d8411181d3033a0d6a1b0c1c9298602242be85790aee356c69f94c7033a176421985af06c242742658536839f0724044857d0af215ec2bb85d7039e10dc25b8d5b1a7e354ca63819d08661a1c0e98409227912de0e784258446074c0ce841d8afa15e41adc4611a790c1eb919121279d073e6df81cf06b606cc71341cf886e110c6f68df31bce5c8c44d88c7039e3c7c9de8089093e133c6f4841d060e377220ec5792822229c44c84372e46379a200c1b306b715f42bb8ba508c22eb20e7c5790aee06dc3ad8570839338549798088812f0c54044c4010392373c20081c9039e36dc0448dd3012e38cc2629719086e37220e7c1c90802073c6e580891ba638cca578dce839f025c26893bd012d07262228097880238cc1ad80970392371472684c50076378a0e4c09706b6100471984c112be00ec6e74097883a0724015888d06b600ec20e81c9005622341ad80891c6615e42bb81cf084a21bc462888b114a5cac21d88972256398c7368885012e231c705856f035650ca212c41d039200ac71985c71841073e0448e331bda073c6f9441d880202247198dc51ca6109472641c988020224719841d1b8a394c72681c9084b5c6421d8e46839310746d68e4d080237141ad8e33096e13142558e4b1bc60724724441d86b638cc21284f5098212bc4af841d1b6239940e4d33f116a015402981c889eb10941ad84f50a4a00ec6f64525811239b401885dd119113d621280891c66149401881cf1b6a02247198031039e0d6c2d58e7309ea37ec01988f51cb222dc2b648f586b64b022d5c0331c6600c40e78089143e4b0472c452586b6109401d8dda884b38cc1ad84010112374c6e78da3098252bcb96888d118600c43eb888b2e4a37248e68db90ada10946e38525216237421adc35b0b5604246d5435b9c2a38cc1ad8a11005638cc44685dd039e232621d8e5e839f171c0e748c5929622de8a1912a912f38cc2e383ef110a231c2ee972d1cca397c72a80a71cd1223671985c7080202246e98dcf039f073cb96486f898e15ec2bb94e902f6513a2eed4632e4916ae6df84019c660d6c2e184010b5600bcb9383ef110a231cb968e65080216ac71985dd06b521062be85771a96118469c45dd805e170c1f78885118e5cb445c887f0fae225472f857b0aee17747348a231c7117760538e55143e252c7358cd71b6116ae200835b1c6616ac2ee8841086e397c3aa972d11962324408891310de06cc8b08e5d1d7a398466b8daf02f604f2437c5ab0bba10dc4208de709a24ef2420c5ab08020d6c71988411cb65cac45388c52e5a397a420c4370bbb38cc1ad85dd0b56391c200835b011238cc2be857b1c9a1d54b9688c711ea385c70288410a9a12742138d77090635ca420d73f084e18562be85771aea120c6b845dd9c9252bc72645ab880238cc1ad8e150afa509444d88c72e5a22a4b9585ab22c239922d5c57d284a226c463972d11525cac47385c31cd239949de84d11bda250c72083031c6a38e438e93a28adb15f42bd95548803100471344138af215dcb8a8411884e356a200c49f1c6613049de8e1487ff023c2be85792e360d2a1adc0891c5d029e27c8457082635d405385951081) (ReplayFast.packedGroup 6 0x101c1d486f50dde0c541858faf01820c747c1825702225a5c8248f3b20aa41a483290af20b1095e18583150356256412b85bb26b63c747e58fd51f6e5ebc7a189f6863b535c180c38d1e3a3f2c7ea84c31889075e1808080813b020418083a925be020404e831506165f6c197409d881202041d481d70746024c18e83ab013a10047f38fc91fba18dc89484b50f05100636b83712ce210040d684132c9a2c4a209c3692c55100668493b719650276204840701020ea41d581d70746024cb308401047e104c944809d062a3ebca6b4413815a18dcaa493df094e1f044f980d32a3e460a200d661015a0c7454384010c6e55248949565094e1f0446a89f321e2036c07d80671976104c5ab8c8b1912559c576441399a609ec18a834b08ea53e2208c4e90879102620380810dea00fa203d80b01011006b4b8fd287cb0ea4adc4081ae120ea417580812e11048609092b281030ea4040435b80b209ea040c08107460d6c04986570cca111c872814f12ba0f921ffc6ad124100362ea800c87cb14dcb388443293e1a321e3cf5722310d6e1d5835b029e020c40e806e86b70d6c1d481d886c303040a5435ba3a25c220ebc0c903ad0d2e7a395072d79075e1d4821f21be075c31594ee866f12ccb4a42d38a6a49fa13bc73f132107a61cb86eb130a347c54792b1135223440f392f683c7276423681e31ace2a645d68d1918c602cc3dc927901b6118c69f41e393b211b40f1856918d22a7c68f80b30f8a49e406d84631a89078e4ec8b9723561e0a0e4cd6715322eb468c8c630f72264c0f3828282fb05f46b38bad0ad6352a0bed4eb23363542004c1c903c6002466b834c8013188c2f586a90d6218fc34985cd222e111466b846323625d2cb8296fb001e005c00c84e909f213fc3a890f708a2283424f92bf03d205f400482d30a7637d413b889b2f220fac454903e85a7023c31182d30fea1fec44588f908463e6470b8f8085a73e6401382b1276206cc79340098d263b9c311863f0a76002447882d32f22170c32442d38c9a3bc20bec63f227639e413b8ec51d123a642e18755005a05f213bc6230a76166c004913283d313fc27c84e912c61f648098fc1204e3de485f8fd483c707240f184451fdd078e35486b10c7e118c8d8800f08d2072422585cd0ea243dc911849f046217acba584ff08a225c449b8a0d09f213a48d88019002e5becb82863f1e0e14543ec81e318d240245b5875525fa30ec82f41e3af2240147b98fcf217e3eea0e4c43721625e2402f4143821258ca002c0050285025e8ae86d4800b001422380051c5e025c21d8ddb1c3600c42ee84c31c4d06de40887f3000300044bc41439c2a111400240a789a65862044c2751e2500160028089036e078c053834f1081029e1ad8004811306dc0f48dbf039215e42bb8e2705a602240d9856f1186231c452888506c2464421c81e91cb2029c7334089800a164c28881e9012e072404486d71bca115cbc4843904ee37546f98da5136a37c42e585eb2e96184430b852b09fe1aa40a142d39b7e07240f4809701120b4c19b8df1087237cc8c8834b10fd0cde6df81c9005e15f42bc857b0aee06cc2b788c31196231c3eb8811110a539c2cc8407000e050213bc0050b2607a4044845700b253cca21914111c61ebc2958d6f0e7e1bea0dbc1c904ee06dc26184b11cd2399419b8e55078e0b4c73543c7839206dc26182771cd212c473283371caa022424f8dbf005e1b0c24684b7078e1f5c43f9178878f02244a5856d1b6253546fc41b784ee025c0e480891bda37ac2548de9066e37941698df1036e230c1a5c7d7129615b46d294d51ba90cde05381e885a707242e08dbf005e285c1f641b78112025c0e48ded093e0f9c2bc85770d861d3c2b881b70622378213bc09705a607220f4c097039209dc0f482d3897a12d46f641e99b7e07a4b91888b10fe24540e441e984ee144404b81c91b7e15e42bb8e5f1bce07a40d9856f118e221443e4277812e36fc0e480890af215dc13b8e5f1bce39740d984c3084a15bc4638885241646447308e630d5a12341e34277812e36fc0e4802f01125c8c44d88c704ee177420482d30d5a123430c83078462265a169c1c91b7e22542e080971cd60d2c6f842779b7e5c8c445887f012e072424f827705a637c42e093d285a707241f382d3011109de24f81c907ce022426182771cd60b4e361848d089509de0e485c12f4907a604b81c90802379a0f1c41d000b15e42bb8d5b03920f9c002857d08c615dc0f18bb71b7e11b455080b318da198c209844a800b07241f38089000a0aac13b925f084e119422585d10a9246d4993854f03fa5204363868708be0b4c0f484831c1107a6155878b03d215ec2bb8d071b1e2a9c6c68505265a3292169c5d10eda195c2f785ba84ef001415581e31b7e15f42bb8bb7166a0c1c21c842f05a60ac413b86150e8e37fa183c57d0aee00140f18bb7166a06dc15581c907ce022436b878b03d21e1422583070a921dcc2a78d7f0d46185213bc097026e376a002c27701ee078c04b8dbf039200bc1f3857d0aee11945db8d7b18da2cd40db833705a617140028d7f25ba52b469083e50c2a0e9c6f043e58afa15dc0f18bb70f1648649a98d00800b15f42bb81e3176e06dc04b8dbf039200bc04486d70f1615e40f487850af61a8c30a91912432)) (q (ReplayFast.packedGroup 6 0x12a4118813882cf08641098adc82734bf4637834d08fa04e40b3939104ca12e43444167869a04e423e84a9272208d41454139888e099425982ad1fda0d340b384a908fa0e3c4e192a52d3a0c64134846d035658a411a823709720c0c4f88ba11f8e00b48e681151d6205e409c8809101621343f6955f27de406423a9002855b12a41a6847d09660e3c4e192a504ca059c18c846d03561c6c7f484472c5208d411b84b9060627c47e18ba1005a0454a7691cd10aa3ab4407857284cb12cc1a68167095211f41c789c304ca12dc15782ad2c52111c1b8d02d0e3640a2132d2a5275a58a491082b30e3640b20b3c38f25fa02040b3826506e240da0b3c4a908fa11b411a84b909a60c0c897816708d214d403f820089a712a423e81d908d212f411a80c1232d12f68cf9282897311f40a78309061e44bc2998f5a871f11f41a6838f2d6a56c21c7c19b08fa12a41c795b12eee18b412a89f8896f3e7c38d8fa2896711f418a84b3069a4e44387870b0cbd0dc61bf8371068a343a25acfe31f72339c7f244b389520c2c11a8311065e4acc060943489631bc437c867e895b102c25697cd184d12a697e8eca869b002404184a9069912ae00484aa895b5f2c56a8345181512ae2e78f1289531734254814f274912a64e68491801242d2247d37f2371094e12a832c82cf094c0b340ef8012198435986f301dd10fe1d8818d074510be34986190c0a020c7564417819225ba207d29d2af90ffe34d831687cf00248e143d39ede3c8425c8ff287730e3cb22435b8be6103c2818022852f014c22f409d992e027454c419f833e118cb828259801211b41ad89ec833f44e40cf919f09d21444004846d046a0964a8092e127221e0212cc43d1bbe1f3c1e7830f062209620cfc443033d0966a42820186262cc20cfc0450bb659c48cf8511001211b49c896b508c6111421b80ef0402067c242867f2eae09642dd9397052e12241dc4297a33e14443c0850d052e0a7ca6183ad248d096600485db08da59c48cf85112722118c0778201033e121433f97571a6e25b4b5a8389088a011412c87810a1a0f4ca808155298609448d5823126660c4c1be8ab903d23bf212cc46d0012467c231840f0275067e004846d033d08060048463272211b4268819f8a16141c0b4813bae0a27b2004d26d086e002409d82750d5a183c217926d08da4ef426d83ff087e067c30684d108d2467c1f3953904021ac42318a410a16005c3b7830f079e08c469b803b06124ccc20586391f421f348d58259082e18da21fd3bd08d2467c24f84d1008a11b401d91c70a12141c70f8999167a07d43cc87a10f4e10c48af863d061e0a5c14f899506124ccc5c38fb0885f10fc004813b0d5a49b49de84db124208c418784259f1a102c634413b827610bc09d800908d2467c356926d19ae09d418995390d6210dc24784cf09060ffc2488ddf1fb63f642128fd489234bf455c8fd5204e1c74598448f8276467c13a9539087e0024270848f08fe0c441e7448f887e516a23fd80b062245b221fc44524d910be234967082770024794926d19ae4ef424f8313085e133c80d9011088a045c75480291dd206cc09d880913de10dc803442f8012335c18986ad203e408480d83ff084b1d5459943e788c6123a100c1fb03ea118c42f4051ac0e1caa01fc9170a6d0026936803f07ce09e4307860d084a1ac43548445086e00241009117277a09d426a80511e5640247758f792026409c7ff8029140501467458e7f1d823b247618e9100a23afa212c6ad204a00fe212842f007e1ab436b89210c1e183435886a9086e11a423182011e2e10fc7e881790a6a2ae407a847da5fa377a21fc469087e13a429a443f885e045c21286b9007e11a4306860f0d621aa410084371e2e1ab426286d7124211fc456881107be00a44064201899251ec100442f8c1e183421786ad084a1b5c49091170c1e183421b8f171e4e3cbca308f24884b445c212847d1e61109635e803f09aa10dc306860f09923c5c7c08fdb02f22caa01fc279222e11f4212803f1d05109613c8eb0807f1ab413c8425087e183c01f84c91d5e127c3aa85c31d4e3a9435c853c884b09e43568eaf08fa09e473c842522c23a9a212d1171d06445c2128117005a06cc0a0880f12263ac43aa859688fb135435e442f899243dc00986b10d52080616d8949106632fc27d8200884b12ac2568f3088472b7c6338c352ace318a20ec42d1e2d07ae13c81ea806700cca8081c7020e1564782802283d7172c9d389d482373f547e58fd91f6e3f4478e8fc90b8a046c82c41e592b614ca0b9c21b0f7a01c429183472bce4da40c3879303d607940b94413a1e65ba21d5c0d913e5027606c82fe8103027404180810756024c175d69700dd0276040809d0ee60c541754409869644a47ea838d1f9e340c7e8430198760c02145c0c112a50016002828a809300140244339800a0ce2045c0050115101e0028b1c85fb001417e4401800a186a1f2c0052ef50ea6002939c874700143fe4361800a20820f8c00503e10c7600287e684af001440b41d7800a1e52088c00511c9033600288e0813b020437b83e5013a1acc1d484f2813b0ea496f8407013a52ec1b083ab07524b7caef83e5262e4eb404086f52fb6257439e863d013e03344a9409d810202741d183ab1876075c049872d0812) (q (ReplayFast.packedGroup 6 0x3c04311920912ea04547ed830b1f6d03068ec836b264e112498a4033888a11b421d80c1038e00cc34295af007611bc353869302723f649448fcf28a23f2a060c1c700664b4c34295af0f461e9c01e846d00761764372830b0cfe12c436380c10272046a060d35d088250a406089530811071e01986810f360f9c01e846d0076034404f81c70bb219fc4b083cf0d6a1b1c0d18fe31fc23c7c7f48fdd05723f9a0e3c03308da56ac3d186852b5e00f404d836b0f360f9c01d8693079e112478f8fe91fda3f74a698fc90e3600c491b860a80671a14ad786810f461e6c3d383e7007a11b40e3803323a21984181822d01be47648af81f50a6227b2116c30308da00ec188846f03561f8409c8f1d16be3f2a019c6852b5e11b4188803b0d2600cc7958f211e623c547978625174500ce01981391fb21a14ad7843b237611b4019803b062211bc34981391f960c4401896db050900ce34295af0d020f9cb5a803d08da10ec0e38555062213ec01d8693167611a4222803308de0f7c8118f2b204e40948048ff51f3a3ffc75580290c4608b42f0859f050a1b64a1e44fb87ce5ad43e386b30a9e0c44a52428b8b9e0a2a26fc471265e15821f7c02b07dd12ee3b684de82e718140b9441d8f7633921ffc7c307fd106626a84fa877708541dd4035899600d21a7c52b069d0cee136833a880f020c903440586de426a1ecd5ab20dd004e009841885bb3254273426787b210120d4c4bb1409051615888ee80fb1a5c2034057877e0b7201ac20304cd005e18780171502166a00bc08304624cfc1848315010608dc02b8035116a01648bf814500a6016400c80172d7e19b42b6862f083a01f40d494370ab1051618a808304f208dca00906f0f92166201ad40101065dc400480570b4a00d41348231046e00ec1848ba10cc21a4c6ef89d91de9015e99f8315029e14dc01a814500ae367c041805300aa005c0a780810b4a088c2ae8a21033a08c42349487092a444a2d2c4d70ba5166ea80833724a516663cc8537099a5a9c99f45058a0a2a722cbc2c90799144e2898b5485b7132c16d45838c0e130c1a389e28afb58a476e457ba54248d20f3c9a92562079c4cd88d08af3159c348870d0b1515de1d296448ae70e0c10885690c8e281c3c497bc8ae3454418b456f846a00dc037456dad7e51d43a2454f888e1dea2a4c63129120a8a29ecbd3068a2af222cc1f70325041e214845e801f005c007810725f6071c2ac43db8c760c448f5863b061e110c1818904850f0a1c60a898118350a1e0388582807311149de80390992135c21b90c48073335c9de828709b6420c26883db10ae110c3be803919ae3fa47f6840b1fd63f9c7f18f7114aa169421b8fe087b7215c9de828709a2127c02c830909690a1e22281d919ae0f0c5d8853d1fc900e601c8287086e0a5c232807e850f113422193bd08b611641ed8549088a1a1c23086b5050e57e466b88570a9e59141ef90a31e12421c8468f850b7a1784311942504564b122a7c6b507b6110c9de90a71e16423c8448f870c46509411585e50fca208c2e186f1215115261f993bc8a7b3f243908fe88a5b33c45f7452592aa4d9a0f5c1eb0c310a5e02c82968a0b35b46b28bb1249e35a217dc2fb2d2513ee15692cd03a214da27ac5cf09e717ac178436186c2211c16b4495893e11bc8e58198867b1bbc21c876d08c2110c04087670cca195c343893908be07f493186f7092a14b4af7901b067a352226fc7af0bbd0e5eb0683971739134e37e87310db21ecc0668918898b133c9de44b98b5e16a417844ad83b217d2248c8370cb1109632c82f087ff1efc3dc8da08297052c0e943dd822e0f7404787df17790d7e10f898c85f71ddc67642f18c2e00243084293888a173417d82f10012488cbbf8f1306be185c33f82cd0bd201149de97cf0efa11a435884370cb20a4c88b8ca707fd0a4e2f480090526258cb20967c85271df41668293106e0694241919f095a3f4a1afc2f10cc60bee24882f18c3208c42e680090c2217acb0184a1088a10dc17d82f12c8a2b0c0ec42fba30e0f3489e847085e30024bb484430efa173430885eb0bda5744b0184a1088a0bc417d840b18d23b647d082a32eee0d7c3998a931dbd0bee28882e904065c0c6a3804505f50bc6004976908861df42e686112ba2580c222804505e2109217dc61f12ee052417d831685e30024221877d0bda11142e6911720ce0c5c32c82f122b6187a178c2f10be9128622285cd0bf611b466b95190c321844bb485ed0bd617a486796110462110c02293bd08d610dc232896f2b0a503c250877d16fa2aec25b8fa1209631a2250c46d061e12e41ce936d094212ca25ccabb1fa612de31b95491d7607e2259c3131572406a254c029116111f61188618878f20a44268e0326890e3e5d58fd0869b0d347ed9439088a10dca2d434d8dae11142218f1d069a3e8476e8fd51fb20c0c01684c50eaa06cc2e183531f6d0d3621b844508863f6c78e834d1dfe4174016945b20da3d040d993cf0fee239c66b916120e241a438c93cd20620c0c825859c869b3f6c2e184451e3a3b747ea8fcf005a06cc3aa83c68653442ca1342ad97f60024920429fa75a25ea145d0b5173509969b691fd08e1068e22481a32b4616ec14f92bc817316d40fd8203125e02e414f836a84ab54e412a83288273) (ReplayFast.packedGroup 6 0x40e0bd8f1c818b084c955409f813e5ce205fc0c500120a9c0928461055a17b405f85cb2b4a040c20c83070b26165421281eb02ca294c90c87410a9626f422584d908f25ce20b2c1eb024a0ab406280090b965694ae884b90c3d049615685ed0972172c0e782a708c2031400484df017e04942fd8d431ad22a746ef944b1a39049626f82a7018a00242e595a509720ab4081841919a60c1c0c0852b213a4e3496681fb03ea080c3b480930f92160496c812502ca57640b4844b072a15342fa416988764fb42044165818a002466985cb0972040c84e816502d225620e7c30b1ded060615381cf08c206020e7c2a7055a040c2bf8093044611e42c9849119aa10ec0e7418189be02fc28886d70bf60ef40c08d11190a31221dec4f30a7a137c0628009017e144436b85fb0302377c3948c49123e346c47e83bc8a7b0ab42f684b90b960bd477b44f389be031400480bf0a221b5c2fd8533030213cc3dd83bd1202242448d887b0e461bfc37b8d1524b23ad44e244f39a361efc62484f3068a1bfc5a044f38e46248c43d83cb0a7a0f2226fd1fd054d0ef633884f2854f031400480bf054e113423842a7854e02b418880c5060e002405f8419055a14dc26c85ed0972076423e84df0be90a9e1538103018a002466980bf0b96569425c847108be0b6e101909d0a690a9e15680c50012334c29b84d9093e17b420c830708763bbc77093851daa3b8ca6683f08207040c0f5c2310189040e36384cb0b96507c062800919a60c1c05f84b92b4a1da408181eb0da65ebc9d0897f003a076415385f483d70ef42388427207a498a081c0c5001202fc26585cb283e0c1c08197af077a555a081c0811461031620c81eb0b962e6a05fc46d0c32335c15682db018a02fc235810328190b6e23685cb2b4a12e41838cd319ae5464a7f8a4d06220c54185846b08962df48bd85352d2e1f4c16d909c8aff136440e92cc8a7b14f41b98d0d068a2c42292c67309e71eec35044dd8b86051222cc51124fd0f8640988b31236075e2cd9267009a075a1d6c21b0b6d0a5e380833f1f4907be0f3867883af1ee41d796ed09ee065437f85bf2806178436c88e90fb61f5c41381ef11b219d40eb4229991a06b464b41cb819201e403d862b020a14941af81cb186d07a62e684f2839327640f181c917be07a44968b96833f4a6c1d6411daaa2067c1f08463045204740cf83e104621754ad9866d0c5e0a5c232870484530614bb78399079e1e6c0fb819f07c2119432d86690cc6184c114819306ca09b426e4365a8f220b49888bc7224d067e0cf8459030a198c23285b10b4e08a430c84dd04da165c0fb848d06ca51e226ec6192ca2049c80e448d8d0e064a0cfc2312d7e1f3c35685a708864d8c0fa811d08da416c340823117aa5dc42d78229147a433c3ec831110ae0c3c0cf90212cf63ca4482901d23f23dda22cc22908b10f8611483e108b30614331847105922df21f0c4431cae116432f83e10d4e15fca42949f09ba353a22cce57045211c45be831108b10f861f0865e88b31754118811d26c201ec03c846d2d7e19b4317822916fa0dbc31f90f5290a35b46b290dd1661047611884430b4a1f3c3e5879b0f32175424684590239123622185a50f961f3cb5f8e5714ca1754a3a879b04522df41e681f303ee111c238926103261b549888063231a256222cc311061e139a08ed6bf1cae2994a3a845916fa1a2c112811d03fa080c943879e88b35afc72b8a6528ea08a4246830f06120f3404b8458891b382424645a58c960f3a246d67b06d90f4e7b783d31fe90d66408803106b216942468fc08b4b0c2c408813d091a131c813448d898604f2183c009091a0c1a1a4c73317323f4a18dc89313c1092e18d824b10c20d222b5c43b08bd07062b580b30381006e2ad801a83cf15a40f3459f819e15da0a3c21f03fa038c07281468b37085474b939e872b07441ca919485c747f417185350b3611b46b5859f28da306a2cfc2bb1c9e2df417185350b3608941c2859f02d616a22cfcc9d18d233fc40a827f1f21166e2368d6b067e333c727937f057654e4abd912f18d22ecc64e823f19fe19dc1768543031a09fcae740ff9ace148c07f8a9f0b3e0b8e727822518d23f4c19f8ccf05760d5c5be8c9d19fe09fc7cd829f19ae2b2a07fcd670a4603fc68f8345035903fe6b38523042e0b8c6b596e902e6235446d8c1b1fa643c443d833f199e166c1ab8903176633fc64e83b1031a036412b817501fd0b8e6b385230b4a54bc46888d5103243c42d492fd1fa62ecc1ab97cf19fe0b8c63445a99ace217466745a59ace148c60d807101ee0214754459f9ace148c8318d1e8b3725149bf8d1e8b331d5c6344489891256122b6c07f052e11c22b0c98b2bd60a5a2aec46b2665046e08d8c188a9f11b40fc86372fd6552227dc5eb1cad115e2f48e56888335a41a28d1a87cf19cc91a43d188da549a1e3c7a904de140c24283d086d74ca49b442d78dee31c215cc3430c0a16341e5878d0e490a1660a8c11069e304a116c91d261a0b5a0ffcbe915a5071e22b844a82374dbc73e8fd281a3244c40781fe81830acc5fb409b822a0c6c1e340878eaa5c1a019c3e7007a11b4019811b010e034404d844708d213ecb5a97570181046e0d5846d087611141f3803b0d26111c09c8fcb1f9e3f6478e8fd50062))))) (q (q (q (ReplayFast.packedGroup 6 0xa349ec8cf92b3a0dcc8f08d5a83b74ccc7e9419788da2cb468c8c971ac634fc41e89408243007c7e98121032e007c22196da8243007c7e98121032f4bcc222846b30160c4411391aa8243110c222801f1fa601d401c8e9d1f423f6c18783030b863c744a38fb6803f048401c819704f6076c222951929fe007c2358ddf044a2df40f5886d0546467a0f5c1210072065c9de841708ca09ec022844529fe10dc235846d044a09945be936110da07e20cbc039003e01142229519086e1194235846d0bf6083c0f48089032e58442f4940f03d609945be936103f31e5c877830f096507ae235846d157612da0edc039088a076c00f8dde824300e40378e4f2372007e232811f088a10dc01c846d003e089413294ff2a32043c3cc879701c60394197855522ea4ef4022830b0242138200fcecb08d6119428a913900ea08c40e581eb0102007c63786470a8907ae23285150462270c0e5846b227201d455d8e8118de3d34ab28647119e45940f58d43190a34420f5d28f259e4894157823f0f06310ca518ce8839711ac0608e8080eb1114221846508d600e407b81cb03d6081c1428233053a2aec0fc8515227242ec8668ec71e1e009c74080752fd603020fcc46b15761194236873303f2552414486710a9e597469b429d8466081c2228465007211b4112826516fa076ca8c810f0f32039414e850d0a2a0a8e227839914c90a76222803929fe10dc232846d04ca1e5c2aa936104660a14221846b233e0f7c8654289a37208c461d4285a77a00e420b42338bb6081c0e58443007243e48b08a4d0501081e103844308d614d48cf901e841f53fc20b8ac322ad081e9de83f503d2049425041eb88da09a430c81cb088600e481482711d5d072e2218fd8837b19c43398c9e836f20ac4b382068347189414440898b9a02220cbc5cd05e10436197911125be4702084c3c510ea246c0894105811a4c2ca6e40e1868a03fc6b385110359029e0bd8527036e22ea01cca8101c2157407085110072029c0848cd707b65214235919f08ca047c0828ed9061e44041f541058a2204746ef40e1950200e4082868b01064d84232846b014e335c236810d290a14d40708c99165e35046b1952f10ba233c0d18cca81c311ac0538cd708ca04149b0810d290a14d49b687b100721a2c084819718c6325c0708d6707b6191c5228e851085065e2328039020a1a2c648846b014e335c0419361021a521429a819715be30b462e952f10ba233c61a81a3a2ca06f4a9c4197814e00e408483db032e00e4053808319ae11b410b821119c22ad41b884390395065eacb95e70c7e1c6cbc8410d88da319c6b48b311a8635943378d6c820b11942358039021201e46378e810182041468e8d43250a1e0c86b97ea820b335c084803908d601e46ef80a7290a292429a40c188da35a468d807b86d22cba03cc3db26bd00e60cb8061014e335c9de80c1290a00e4270830f0efa259201cc0c1014e335ca428105032e4ef424f8857086e11ac030808300f201ec08484d106be0d3401c919f2356120c1e1830313ce3cac7bc81eb204d00e67749021203e401c7bb8f2913fa250c7df8303007104160cb93bd086e11ac03080a7010601e403d810919ae4074811810509a20d7c92891aa820b40ac81490230eaa402c4b584e1202a0c3c29d877d1b3103060cb93bd093e176c42b843708ca0184053808300f201ec0848105021a335c07b916103463d2463d835f07f2083c7998b2901823bb481189dd202903069de849f1ee20302107c0a70212409c778900f17564062060cf330182331c77540c1841e0c0c01c82310181083e38d85bf2962244c40787f90eca3de40f5c9fd1f81065e041807900f60424082810d032d068e7af886a832f1194030844b032e02a489187430a8e1d1c53a82331299065e232844b0152448c01186291e3502e676e8fd50366065a053c1a3014e068c0419551021208c437b831108d614dc05c41a3861604340d18081010601ec08286f713be1dcc03080791eaa08c4aa885d10886042442b8ba108fe18ec18041a380c21744041807900f60424118885706160c54188820f1742263c5be916d08923f22053c31108d6029c29b8083021208c45be846b014e02e6b388fe5203e3ba415980ab98de4d7a053c0ab010601ec0848105021a0c44118852f034602e405386291256112c05485f483470c442978083021208c45be84d92a860f0cbc7836316c502e6188852f010608c437c849f034611ac5be89d9097a11b45be87d3010601ec086933d0a12141c4cc8e1f03f61e8414e88df017212d20d1c3110a5e020c1188b7d0156335c232970513b20cea055c08300f64bcc2eb90f701561bc42dd8311010601ec0848079021a26341a68b7d007208c48b681a30892270c17a836712ae5ea2055ca81021a02ac18883cc81570c44041807b0bae4e9c2359439015616bc4cc810900f20434979898d233e00e44b4844910ae5ddc1a440ab810601ec2eb8465274e43dc2359439086e4bcc03c8109020a04342368f5f082a510c4c685af03d60d6c89380ab15020a8c58687d306ba45b41a641eb88ca510c2f981fb03d64e9ca1c850a83d71194041810900b201ec2d792cb0b4e11b422582310cd9073e142852083033f24a378edc82d312e415141658e7e4c9a092c0bf0b9612e49d784cf1331) (ReplayFast.packedGroup 6 0x46f423281971a7e09fc940922519f2267411f8391148622aa05bc46b08da358c00f80c08157007c0e58005035e495400f8f4d00e602f4235801f157600146ef8e8110965594af088cf0f0645942328ce9251e3442039c01f08d602aa028cfd91d3a3f2c18780731e39007eaa88005800a08c402880bd16b2014460d801f0ad202dc1c09248816f01440698c0080a302dc0028051003e02f401c80cb29fe02ec0649249125a0adc93a87a32bc9032605d800500a200e406594ff2a32007c23682bb109e02f42358abb02fa0f7c08089c70f060f2428888792576235c28c92b10f3902ee02882bb003e02f405d94f11a3d02ee23280bb003e014415d80bd08d62aec06494550ce2348a064c051057609a423683c08177007c02882bb017a038c05d80c9068e2acc95888d511fa48bc2328c568177038c30280bd08d6014415d8abb003e02ec291952f14e21a64af3875511fd02ee23580ba81c7014415d801f017a5f2c302846b1576038c496945511fe2c8a071c46b15765f2c236884f0026347c0d6836905721444a4d879d15721b5ca9a8b3e80a3007c05e846b08da02dc3e080e301a62aec0288057035a24b443b88fd01ca0da415c8e7b083a1d5457b40e588d646ac1db8d6c81a7393c00240518f8211ac55d80e50b1e234c46a891b11fa034c2358d1d0a461814028878d063d03962358abb04d211b42328d37172e0f042b481bd2bcd038e13480051c9e3b2a069caed083a2c82064c34306822ed47869248818f119468840b7803e11b41348005017a393c3d580b7018e346c1db836917a5031e69a83691b4102de2368abd169e0edc58f401f800a393caa080bd01c602dc2358d31157611b400f8f3f0489007e338846b003d02de1188005817a11b4064822526da2df458687b106de031c0728c6516c6051c62092b111a223ec40c88cf10c6235c2b48211007203dc1d88b19224a1d4c39b818d03763d94056808d232600b408a810f016e034c3fa831d221a2134a6e8e07064200120a3cae703b6321a072c0c7019200e41128b0d05760a7c05e80e5044a0aec5868b7d1666051c68781db8a460b8a0a3c14704fe32720a3c0391d2a3e440bc830f1e29039623680e5028e2af40908b10828f11b40a38b7517222f4ca9788cf22ca11949478bb8828f051c090c1211631051e2368cfa82434ac446888190ad248f4158912481cb15cc7d380e508ca2dca072d4a9120e235c2b9952f1761031e0648225161a11ac67c80c9044a0aec5868039053e2df40a38b6f08d611b407283db1f22111c13f80c71fb103962358c9708d600e4236923304fe2d1ca918d9b1d2a3e6c19f81790a6a337ca958f14819311ac07292a908ca11ac05e80e517b2032455d8d1908d648d43388d3e81cb032405e846b15760394090846503d6076c5b1837f13a62e920f5c9d913a635120edc569070215ea090cb97189e15cc68f40e588da02f49648d6b08da039463240e388da3622064c46b08da032407186471ac602f42368d1b01cb0dfc9248569175d038e5b78f89017a276468f951b1ad903266348c4f017a2d8c23592b710f2235c9588c62818f191c65440bd819200e4a7780e501c653fc10f814a80eb3a7c7f482711f91007e2328d3e802711142358013088610dc00f8f490a6d007e009844508d600e4022801f044a2df4a7f9519021e253c181917a803f031c0ed93bd093e004c5269161088a10dc221846508d600e407b94ff2a32105c2a8801f216a048413d9705017a2da410381ea803f11140ed801322c201d421b80f7003e07e428742079dd63aac8048f2b202605e408b8af083f3004c22280392a3211942358515266907ae0099161086e11140ed807501ee007e78e8fd11dba3f3c7ea802d003d031e0f58e4f007211149de81eb018e004c526844308d6081c3be81f908162f42103c1eb088a004c8b08437088611ac15e82310bb60114181945b0a5a2eea0fcc445078507ae0ed814788d6318a063c147018d076e1558121216a004c8b08445086e119423580392a32516c13d9705266a56143cc936d1bbd04860098a4d094102f68ee958481772ccc55a8b17076e2cb200fc623283250aa009c44508ca11ac01c846d003e3f4c009822504ca043c3cc919f2ce2038c072850321d9004e00f8fd308ca11ac00985152271004e090801f1fa611ac05e9333002611ac596801308d611b46b184651a7e19c410a8d650b1a08c460a40138242007c7e9844508d602f40098523277a4ccc05d8d6d076e15dc8d540138242004c05dc01f1fa611acb388d252665004e05e80bb0242007c7e98437088611ac01c93bd07ea0fcc0ed93330026253c59983b7018e46aa0edc01f08d6289205ec01f1fa611ac69b40bb803e3f4c2358d37024207ac13e801f08ca08743e280bb017a2c946938aee817b4ef42358039088a546400f846507ea0fcc0ed8291051e28943d483c72e0a143205dc12103d6007c7e98075088a11ac01c80f70a3e07e416780bd07ea0fcc0ed8291051e02ec1378a2481773f4c26884cf1fb63c7473b817b01763ada0fcc01f1fa604840f585230f8a087413e83cb10e221dc8b288fd1936119401c846d259e35046618c910d420b542fd823f048209ec60641eb84fa007c232846b032e11ac9548d1900721114073810f041253fc235950504fa007c21b8c63175a)) (q (ReplayFast.packedGroup 6 0x22ba05cc07308da021400480172722540401b846910ae0964b20807f00aa28947e985e70a6e1224aab84cd093e24fc05c8f1c819711b411880848193594440f4049898e0122000c17b097e1c742ce8913101e1fc400040c1818211ac54d40c198ca158c0c781ab041a5bdc33e881b21e203f405dc0db016f11846a040b5869e355490c8b2f2b6a35a2055c0ad01f2074c0c481f080df01bc6ef92b51e9a31bc05e8673015602eca098081016e02d406083450f5a4ba45858ab50e424a443c18e3708d63a02060c319162e2e5c1058ce904fe063406082ed06aa219c43488b3108e0b54967823f038a54e427b8d14818309fc8978d1502ba030406c80c7800a2a3a060c3b506c102de05d9413016e01bc6ef82f510960e44aef854925bd02ee05e806f18de02ac3dd8f4d0ce60ed405b8ddf0e9e48cc32380bb19d255ec17a95b11a2a2e5c4ec86ff0182345c39a8563242a0442060c1a70e96262c2aa40bb817a191c03780ab1e9a48cc6ef834506fe49dc58595b1156902ae7a680bd0ce63474598821501562824a0940ab9662347410a80732bda02f46ef8081176202aca71887911ae11ac7409565130a14448cf96712626279a05bc06f1bbe1e843978f4d18de02dcabd82f50e820cb4a09823f017a191c05d8d1d166208541bf83e6817b01ccb0740bb8f66191c05d837f108607841f340bb8ce60ed468a86ff080102de7a683b518de1cbc0398ddf016e02d405d8441068a19cc3dd8ce904fe48cca09873f1a2e49ac4348865108e04442a186ff047e54e468a40bb9a3a35a464d81dd19f902de58b8b2f03ba2c2a05ad5e1010248fa055ca9d19361c4c5d8405180a23d32052d32f08e101e6004920280e7377c76589c31e9a01e40398009002e11b49c8846908c652ec740919f23c627b4447823f0e9101e62348e81143234740398d150dfe2c5c28d846d151e0ed406c8463220a22bca978d11031211cc467867b1142033420d853f0e5e155a039c46300e6377c765911b1e9a54e411f811f0a22478c912884911ae223c03c40739d96377c88d8f4d08da3474231807300f311a47404073951e54e411f8d11023e4894288884911ae55f2037cecb00a3270c6ef403f802e0024bca4025802e0024b5a843b24c9005e2318017023a198c01280170baa110c01f80332d2a09cc01b830b00c20c5413486ad08fe0142030cba10c623bda028c69300a100fe3318025002e0184330803e80c3005c22187a502723f4c2789670807f1ab42368337006654044ec8039290a494c76f819f11b900e6a428738802f00940418061088611b400480170baa09cc32a846900720b14a9040398d5e1a9c234803f0cbd00962218663004a1ab401985d504d2018434986610caa11a421c806f00e64e1401c813903c60f7c08e82c5194d01ce019830f2ee2078cb2281390ae901be8118ff51d5600ac7ff8f4f1fe90096356866300c21a4c2ea8033047a119c012806f087201cc7e58e9d1fae3b7478e8fd51f9e170426181b3011e02d44f1407380e63bb41388e7880e701cc7fb8ead20463cb40bc81b313760d64444407384e23a847518eab1d0617042f081b30b0501be234866300de1444357846d0cc2070c60d8bdb181a29dc60a91af01b626a45ac406188c65c14030844300bd0186231808300b211b4a85813a80af08d44a94051a8ae3dac7eb86091f9500e67e68fd71e9e3f2a00fc15702b21f8a009d33326bd00160028013003e11ac01c82eb000a004c2359697000a4d8400f80608027007c0028051074e0e74235803908da01bc28886190a6a004c182912f23720a62009c013000a007c01c8051074e01bc23590bd0a6e14d423686190a220e441ce836f017a1394aab84fd0216015c0958cdb2185015e002801f073a3b2a028c051000a4d8400f805700c33b2c23580051fa63494b38405780a200142358d250a6d01460029361003e11ac01c806f0a22014403091d11d9601e2028c77d0009007e118846b00ae0f44999801f1a6e02f48d5837d24b621e446b80052ce21bdc3e1919f0a222aec009805122fa5e5ca9a89e72a5e2caa028c46b00ae4ccc00f8d37017a46ac1be805104fa00140d78d651d0202aa02bc01f017a11ac236807300ae3e2c628405780ae01cc028827d017a11ac00f8005035e02946b291bd1a3202ae0558465032d02ae59680e713860ba48a28cc8814b015c028827d017a11ac00f8abb000a06bcab281ad11a6216c052822901ce270c174823f064d0296ab288cf22ca06b496780c680af007c0e5805100ae46a413e80bd08d6007c55d80051bbe3a04af089c32aca1e0c15088cf19d20294431926b2b3a345a02bc05104fa02f4235801f157600146ef8e811386528cab28f4d047e03a446740518156015c00f8269000a1d3c05e801308d600e423680f7266634dc8d5967106fa1bdc7ed8e9d1f963f244d58fd711da0142055c05708d602ac89c84650a2902ae00f8dde80af00140d79255017a11ac00f8abb04d2004c01c80f700e602ac05b80572aca06b446788d522ca227c47e82291a3a2e5c58b953d0a4a17ec2328d11251e4a04967922519d22674157823f07221a444554057800a06bc92a801f08d63464235801f045211b423580bd003e2aec02b887711fa21c48b28879114621d44098269000a004c01c80f7125217ec6b28b2d175a) (q (ReplayFast.packedGroup 6 0xcc004804708d23054596803f8682480201cc469153100ce01c81ad0b0e467c231803280730efc03940338a22047a012c23100723b72004c469004a0efc0398033035a00240778ed28013009400480172d6a4e4401983bf00e606b4496851100f259c48cf855b07122cac1b48d5e806700fc040803f004a0efc03980171ace08c4019980b2db500fe01283bf00e611b45d6803f0462072201fc025077e2864039846d153200fc04e80b30462318a03ccd6d01c22cca012c07b015600941188c4e804b01ec055802500e60aac236846903910096231823108da01ec0558a8f1a22036c2348d190176347468f87b300e6313c03c8d13004a411468b92af075a233c46880ad10c623ec1dc8ce9247e575c93540798f661c0c36e89830aca1e1c35f82b30759009603d80ab189e01e46748025077101e6236807b01562a3c68884691a3206ac68f8d1d00e6005c3498b170a8254bc68a88cf299645943cb928f00f2323205dc213162d02d62318d10815711a400480172eae1a0c3e7871f01564bf451e97cf079e011c3768303046e0c3c4e08535062502ae3e796710a6e46bc0be901a80f7554400b824f1a3a11b4547803f191a313c58b84691a322864abf83ab01021aaa010c0172721006e6b4807b1a361efc0108baf0036353459780bd2ade04dc62c82051e3a35540ad8ccb2af644bc67d9667060a0c341b988bf0086411c260905080f72cbc03d9187004202d41ce8d6a80f701ec0108baf1ad2006c6a68d630ace08444e888d110322cbc09b833f19960d5c67d818d0376479c6b583770f9658d4632407ba3fa35a400d8d4d1ac61474b0f40219ad2006c6a68b2f010235ac36e8021017a0cfc665839b2f5a0d5c8c38c6519f64ce46b140219ad2006c6a68b2f2ade02046b586dd1fa614cc29b807b230e346c10a93ff00421c041ba8ccb2af633ea03dc01b165e55bc7e985370a6602046b58d6906de00848fe8d1a8043088c274801b1a9a1b7459783c5042a31249ff810910e221cc2fd87871996459447d8a0b225e05aca9c855f047e35749ad819d08c221b46a0851501ea48940968c9904be06dc12683f7010610f200dc0bb016e5c3405580c118ca006c5d78d6b070600846b187b7017601ec05b8d5d170a19f45be8a9a815702ac59740c180362ebc07b8cfb022235ac1bd80c08223554405b40f7816e49cc64c80bb06ae332c07b8d6b079a0ed403d8d5d00362ebc0108d63016e089454d8b2f01b2056c05592e681ef1bdc1c540c1817601ec010801b2d523f9a05dc36f00f6357400d8baf0042358c59780bb015a54cc6b440bb800a2a6c03d801b00425aa405d867d1dd502ee1cc80b68037006c0408d6a8037001405d8c650042358c597821700f635742ad8735016e088454d814f073611e4a918cfb00360de446791c510c61b5c2b840bb8efe02de05b80211ac6346c03d8d5d1ad6156c08880bb018203da088c0211ac601ec6ae8d6b0ab6346c056816d019e31941bf80f7aa4e4752060c36f2c8902ee0108d6300f635746b5855b1a3617c492440b78102001454d80211ac6346c3e2807b1aba2ebcb54818f050604e2055d523004302ac5d780c11a3600846b595ed08d62a6c2308d4101b6264c09c40218182346c055807b1aba008459740ab817635a40608d1b165e085405e939f10f22014055916f016d02ae6b480c11a362cbc05e8215273e21e411195ed075e03dc0bb84611a82036c17f814f015503de2308b2f142a284c6b480c11a36024c6b580bd01ee35542958215273e21e411195ed075e350406d82ff021e08140ad811f199503de10a939f10ea246c459881310f6499c03881d68183570403d96a51aba2ebc06095d31ad50086010812b1a8101ee07b807b1ad604ec2f8811080f7051c03d873f05ad051e03d834f1aaa0dbc0a38d6b2ba60744597815d1a3635a405e95ed0a3606541dd82050dae21d4098959309c9051e1b78111817603dc09d807b069e04446aa413b80f602d459740f7817601ec1a78d55012606746b580f706de275c088cd690f662cbc1098a13142a346c05e96cf134221d443d807107c103de0498d6b29c2461c05680cf0222346a03dc0bb01ee11c403d8d6b0176358c5098a1502c2497c5d781ef19f501ee03d82771a3501ee6b1807b1ad104e66928c648177001454d40b5975e082cb5281391a9a03046ae834f1aaa11ac0ae8a9b0cfa02ec07e8801116602d421f8cfa82732ebc6328383041611ac2308a9b1a82036c33e921f038100865d7820b0ac6063c3dc8381256e001443c8a9b100a036c252916f02de0082095c2150f721d3c1df85f1079221e45d788d7256211846b1411198ca0dfc3dc80bb24f1043e098816f0155042e21c805a8203005c230819281d340a481587552045039e1728ccd1ecd039660a95731659038e0bc84ee81a73054600909327e64922065d79107d60c0c8fa92d101733f1476d82b11f1d011e02380cb0065011e00b846d010a00249c89501006e11a442b82592c82258c03f82690d2602e4bb8936325fa1f3cbab830f03e6034c023834c81a74e1406985350bce112caab863281a73ff47f98f4f2039011e00b846d010a00249c89501006e590403f8055008e215ca908489086e176c9de8cbf0f023ca477490071eee4c7c80d896d005a08ac3298ab90366197435a8bc307ba) (ReplayFast.packedGroup 6 0x10847558f9d0c3a038415240ff816e025c00b80cb290e5afc1ef85d5002e05640fe8432812f02dc04080170196025cb1884fb028e03b407a8e570bda115c101833103fa498c07880a50cae563c476970d01fe0c1cae88443092a042c31d9129231245b2085d33303a9025e00b80cb0216001407f81890cae199404b876b0ee2283c0a981471eba07f40fb879e82a7025c07f81890ee2042c00b80cb0cca054c08e915f03ea57d429a4153802e032c0028665016e01bc0a995f71449054e03795f51449025e00b80cb0216001407f8189012e195c3328081016e45fcb86814703fa563c93191ad2bc23fa47e48fed0e123f9a09cc4052435042e00b80cb01fe062404b86570cca020405b93110bee52cc3d485bb0216114449d813916da11d42428493062e15bc0a941398cae199407f818926221ea4a5980b70102025c00b80cb021611443e5893b0bee4c1421c84470886066418484e5218a516c17d95df2251042e0c480632622256c0c940978cca02dc00b87730bbe12ec36480cb0d1e0cf45c4809681ff005c30c80b701fe3f5caa8806e81ff005c05b84470872006c07f80cb010218fc79f86050272009477581bf13ce326c280922681ff005c30c80b70102306422380ff1dba15f4776872128ca3c6205bc0b7021642e408580170baa08e411882c1016e3ea40659227218e0be417b898902b1042e1188197002e042c06541978cd6005c118847d04da305c05b8511014a2f9460a81272e1e0212064c189033a4f6a05bc2310192005c30c8083023a46e4b3e8fd71d3a59c4b2880fb0c0a02da0c9c68f2ac103263348193002e032c32d866b023a1f4c0cb845b019206760c48255262103261b2826d0191065e08e913908a63f4a0c9c5c91cae13ec25c96310bda50541018017028d0626007827a800b1a3c0798004830f005c38f4163aa5e234c48d885b0a461ef419f815b29a2058c33385b2820f16ec343810682db0ed406c825682d746e41b795dd0a2505865998c1b00e20272080c52b09cd00160028100814b0014052409f800a027a0acc0050919053e00284a2828f00140c9413b800a0b4a09cc00505a104ae00288448077001401d4121800a162208fc005080d044600288068213001451840ff800a2a8a07dc0051e05037e00280de81ef001456640f5800a5ce2077c005286503ae002979281cb0014aba40e1800a5402065c00508e103060028a66817b001453440b5800a2a5204ec005153d02160028a7680ff00145304079800a29fa02cc005152d01560028a8480a7001453c4039800a2a9201bc00514f500960028a9c802740648138bab201d003e0028047010a09e4118809d001e01bc8fe937f2aa2004ca42850518cd004e0028047010a08c4007806f23fa11c411b803700fe016402a85352bea01e2007c09d000a021411b8231006e01fc02c827910ae3f6c0078fc9002647f401294850b2616547ea83d90ab21d6496a8c68804b001400991fd001e3f2401b807f016a3ecc04282310072019c5988a9d18ce326c68e8215161e19cc1599238802702d404e8005010a08dc023803700fe014c02c827908e2004c2b5937f00f20092007c09d000a02141188037001e01fa05ac09d000a021411b8231008e00dc03f9501016a57ac00787a30f363f6c7e487792b663f649448598801f0c3c0078303069a241205ac79b013a001404282370462011c01b807f00aa09e482d950110ae4cbc0528d9f01d6099460394a501be00944ec859505be3f2204ec09d000a021413c823100de3f5c18a834d1f96170478e830b1f6e04541888fc920b23f52009c005010a08c40378237008e00dc03f805300b20154a80885708e202945128561002657d42b583da813b00dc002808504620c4418a804700fe014c02c950110ae47f49bf83cf210a11c406f879b032615842fa4079800a011c8fe8471006e01fc02c808504f2215c2b68429058a17e429a853717fa16ea027ced90622032c8f540398012006a019c46900f200cc004800524fe14440278c01151e346401c8b17010201c468f87b728ee02d2027c7cf235e01e43498005013a013c53f8b6318c626e44db81ef06ae3102027c09d00f20024002927f0a22013c5d68a6f108a1edca3b84631749013e04e8005009e2a6409083571515013e004809d009e079c07240ab800a29dc5ac8c1503ce2f6a04ec009013a02acaa88b328157013c1a395511ad901e6027800904c1013e02780ab1c7a00cc58b8033009e02ac71e8d19000a2a3c05d8009180201c403c8d1c8157013c0198009000a02ac6008a8f1a322c5c03880811a3e1edc2318d1108b251da055d2fd009d01ee6b680ff1665013e0278005165a002460a8a9900e2021474e404f8012013c5d8800514de086c42280791569013e01c97cf009d01e6a9788d521e20daa027c00900721f3c00b807b000a01e45308a9d06ae289493f8a8b09d214dc0908377093e2a7c0279057152d01ee004800508b2002403c81e7016600e43e7801700f602ac598957d11aa43c466c8463164902ae0048071013b554460d407b83ce02cc108840f01f635b459890f10af223546a7858b20ae279a03cc00514fe4ccc56f8c672f261ef49b481ed030d00e60028033072e2a3c0048c01162e01c401c916f016900e60198b171a3243c446a952f1a3900ce01980050072)))) (q (q (ReplayFast.packedGroup 6 0x1648c38d8b1b0e148c03180d916a6324a02cc04b05960b1c3be840b00722cfc1188d29010600fc611404ba77a00ec237404787aa249200ac0150087002423e40158012243c1878041007600148fe85c9017e052c18480812b5645c40308138800f001c0078eae800f000418a8015000e0dc47ec4015800200541848fc4802b010c8168015000e40a47fc94df11021f6c7ec827127564004000803b1dde009c98485a111823df444288e723de4e8c0d484af203e11d480b4043862a000200acfd9002a407c017c17f1661005685b8000800f002400385fb1fb2243c7be826b002a13d480040078012000488b901f0b9a010c2fd80671c56006c9798ac32e7640b424f9017204a1ae42228eef086e1a748068907011e14ec00380cb089a107c017889b1ab60164454821b01f211ec24084ed023207c2017c02f091615440d28f1701e207ec0324007801217ec00d8001222e407c2e684450d3a240442d8eef004e5cec80b8ac3093e186404481e904d23df48008477063627ac275889129a2355a000c009001e3abc7ec800104d209c413590291de63df2000c001203e3cbc0078eaf1fb205e401480471ff201cc44487f327de01dc80080070096038c7be902d017e40a48f7847523b6405a023c0091e5e003c75781790052011c81480bf121e45847be90170faa012c4fd40478bf6011400791610ea20a02000c00f1d5e3cbc7ec805f1efa09ac025851102f20004814827b0e42178c08d824b06163f12000c00f1d5e3cbc7ec802900be3df49eb87f31112011c00081e92001017e0078f2f1d5e3f640bc804d291e40a2026c009121d0006004800f1d5e3f6404590290002013402f40018012022c814800f1d5e3f64000804d84d602a2000c009011640a40078eaf009a3cbc4bc87eb0fae00048a580a88003003c757804d1e5e25e43f788b90fd6022c8148fd902f213a42759017013640b425f871d000214a481785692049026e0048fd9001e3abc79784cf09323f1404d80a9921e3df2045cf2f001e3abc7ec8179005222f413893ef27c647bc3f5902d0fae5d6c262901680e73fe47978031225640b405f902923de0fb2023c87d1ff100560049029009a3fe40158e2b00ce011c81685c7002a54241f6821310fe1f5c414805f1fb20f5c0ba803b1dde03e400d890f0d3a3df4483822b22963d8c383808a80bf3fe40158047205a171c1f688890fe65e347ec4047805602fc7ec901f2f1a1fcc444887d062a3cba019c971085a3d72010c0bf0309005e11c823b04ba16ea004c017001e00243e797cf2ee202a40ac90b50606042c0c3805f225e4caa00bc07308d215d424f8a2509d2118c0078009008e5c1400b8159216a00ca00bc4690aea003c74e8021002e3494b6d800902c1011e0078e9d0042002400b805f216a2804023904b02c1011e004800f00be42d42348575008e15dc1b7830f1e3a388c8d590c2815311a400497cf0275008601082ad0bd217b42f580bf08d2002400783110616047402f9771065a04948cf967c804311a4004810b0042118c073800f06220c2c18a85d92ee205bc25886f102e202a42c8811d016e10dc0a3816b2f1e5514b3e826d2ca105ae02381d908d200248cf8a2502d6422a05bc171008e005c225805f016e50248e9934320e502a637885d906160c440078047002e1354265844b00be02dc054940923a6154c3a3825b034208e40114171808e005c16684ac82df17640078469277a4f2429b805f08d20024aa280731449039e4b09176808f011c222805f095605ba019c009002e00cc0738e9d1f963f647eb8fcd0b8a5c5c1f7416f888a017c004803301ce20b42348411144903f61098bb319fe02cc1d8928b031a03f464e83a30ffe05740ad88191ab2333c0dc911b02e205bc0c54129888e017415585d50252064603783da8317020c74e416d801e3a72046c0830c320c4c0a98fd6803f003c27a931104da09ec608400d8ce603641da821b2aca0034253953d2e1e018c46788db00d201ac8b29185123a1894046801f032205b44d1401f87ca0c74a11801f106105b606c818d031608b2082d4472aca1e348d940d78ad2484c46888fb1032233c43188db0f6e0ec4bf08f65031a5e1439b9125015e1d8435d82e102da0c7406b810482a72d2c56440a1802e0282070c66b01c101260a9804883270d142cd4159801e0a2a06ec71901b9054e018822e8297005c4cb40bb843202ea0a3c5d7264504a600b9474823f005c362411d847215ba01ac1f50069042e00b96b4820f005c53540ff802e5afa076c619023d0286050800481c304a400240c9a54a138a05bc017127d025e26389e280c7104c4cf405da3fa0012017c42712d5003612396e8800b025c05b8017132e02dc00b8005001a025cb5f845d00b9003600280b7012e005c017800d023a1f4c0c480172a5a17548b480c8801b110c00b8005005e062498884ff016e025cb5f953708ea018ca43800d0a620c2c184920c805f02dc04b8017290e5afc00680b7030a02dc04b800528f209b421c8083005e02ae0558c1a805f09b409d90b909f2123c66a8e9d1faa0a1c0424005816e025c00b94872d7e00140658447005e07f40fb80f101da052a017c5d5020d00162218447002e032c002844d016e10e407f90231dd640247ff8ff5011e170401783ed10fe1f5c4459427258e) (ReplayFast.packedGroup 6 0x6c339870107661f0404e821b143a286cabe8105094e54f446988cf0bfa180448d80cd0e4e188435b913e80a3027400d8d6d2afa236c43d88cf22ca086c0289155020a347c2fd86051836240c64e80d901360b62028c09d003635b402881731665014604e801b1ada55f446a88fd119e459460d805101b20b64052852480a332744818050806302040188d6c814b17ec04dc23f031100c6ae080811a3e11840184067842a0f2c43a8813130e454a018c08100ce0294111801b013a08541a283cb10ee23f4438916510f2228c402887510b622cc1d781ab143a286c0188d4504d2036c8b7835107c6491434f82ff00d601a41fd86010bfa188c0a2810f011e4b3c04d82491ab2099c9c78157199e55e40ef40a581022cca04dc3450a3605740ca8b81289a077a048ce9d1fae3f2c7ea8fb71f921d347ed408dab423f4a004c0091795006e004801a81170024052408980123532043c009182d01de0048c6480e700240a9406780120ffa032c009024d018e00480e080c30024366405f8012048202dc00901d90166004918a809700241e040478012545a018c009022100be00480f6804f0024654401f80122dd2009c7571fd1002e023800f0886001c59493bd093e012c00590b7088a13240098ef11cf23b9c4d98ecc8027003c85b801f086e110c00380130e36009a009d0b700263cc2013cee50eaa009c7928f270c461ae46fa910f21c1009e3aa80870b3a0344753401fa04e3aac79589b32025002ea42801f001e11147749021277a110c003800b20363614268803106263ca404081b3157d007e004804b277a110c0038b29001e14443908445086e016409884d1003e00bc00d80270d2e35b4040877d03a250b45d8836f1aca27fc6af40598a221c84100404ba77a3f540258fd3216e111421b84c91e3a3b741c78fce8097110cb6d8fdb277a001c00785110e32111476e804b1f9a007c100404b82da10dc7e78d6d011e188c0e88329089a00e2013cd850096009c75887551d55009e01388bc8097400c3aa8ffe808f3f5c02393bd0886001c594800f1d5a40ac24f84d709923cb40749023202a05e40148585292a3f0c1818fe8808f003c7568fd7203a05fca428b308017406c808849f00121d5435c85bf003610dc8038623001637d42fe85ff111624f200fc4db09ae00ec007802f008e136c22180071652134424f801f01d2408c80a804b086e402a025c6b90c4614ec6fa889b11ce22a446386e108f6145cb94401f808e110c00384d1001e012c755801f1d4d012e023871909b6110c0038b2909a2127c21b804b2026402435c86e71216243444587db284a037422697051ef1012e2688437008e1c642218007093e1d5400f90050b3a242c486888b0fb6509406e844d2e0a3dd2023c4db0886001c268849f00763bc480c9027086e403c7c0918f113622a4a3983091f8d007e24f871909b62ca43aa86b90dc2242c4528437003e13a49d4847b0a760c247dd402fa90a3ba476e802f1cf1004e21b9161002500d60048618803300646928034807b24dc8e440198462006201cc00901950066222801880630c4ca428b508033006401c82cb000e00d424f82bf00760aac0188f310eae3c543128f21007a00ac0078e828063006401c82cb006a0afc16382ab006100f62e280468063001c01e85a30c4a3e547d18f9d006226b201ec40b000e127c01e8ffb0b8a00c4023d13507e100f60078007093e170c7008ff51d4206d432788f7101e04f40bc8fca80730b2c00382c7057e3e4c312803b1e3e0aac0078e9f005211147ee8007081643fa00cc2ab05960b1c15f8035019e030c025803d0de20c2c2ec803b0032435417381fd040604bc26580468033111401a803d0596001c15582c7057e033c061804b0de20c2c2ec803b006646e400c805a806701647ea4019800e44bc959825d002e1e643d38cf104c600cc214801913d23b2c01c405b92660caa02ccfc91e3a3edc7e581150121012e01e830b0bb200ec8c38083079a0f3c0f981f503ee1e5c3cd843b0012001c37885550c7a16ec025802300b2117c065405980121034065404b893e04bc26584cf06262ae4030404780123b2c04640399f923c747ea8fd11f96045c0484035858e00f401c804700b200d4aa882310616012c16580c31f92020496f8fe7256644c201ac03900b208c416382bf008e012c16595510616017c04085d90076111421d834b07a600d428880bf021a016c136965f03fe0f5419a838c80b7002402d80ca80b300e4023803b277a17649e4834a808f10ec067800900b2012c01c82bf058e011c06540619fea3e741ea90091e5600c441a83f0808f0aac2268061061605f402340618742018a02cd3bd0596001c16382bf1f26189401d8f1f00960aac7ee85c500620fc4067887f1106222c0e6864f0e9e3f9c0a6853927a210ec7f0404b8072016405f804b058e461c16582bf055602b40078e7500c2018e689806319ee017c185981b1a55018e1ba83731aa202045d34061801235340038f931d3e3f747f480b51a264e6c49380d901aa068c43f4059809600ec02c405f8616194202cc00f06d9012e01d804b277a0f4a025c039007639d41a580391cea003c05f82c7230e1764165941f2b721f242dc82312d9625442748ecb087900e600482cb058e0afc025877d1a9a02b42058b3f0072)) (q (ReplayFast.packedGroup 6 0x242000c001011a00e466b801905820af43be81d90626102c1e18ac08003010c00180390002023466b804d1e620c4c0148f28809b00e4000808d19ae01841898ea9009a3ac2030c00302f22b7a026c00300531c745724001811a00e466b8fd31d3a3c740bd800100062b7a000c08d19ae3a7478e80290032110c7ed8f1d00023f5476e8f912db2388c26e40398086458421b804d007217340f484b905b60182026c4370006458422280bf009a02342e691fd09720a4c1818ef71876516a048c31315bd0236979830f052501067f2901b0eb6001a009c0510036004c3028064802748ac00996e6807703ec60c4015812a004418a91fd216e00ec020800f002a0c3c184808d012217540838ddf00de10e432d9102812b0014046c30f062a1df404a4023ac26244473c4015802a003c02680410b9e445c01d8097011a00e422584290856008c29a4097802202fc187809480470aa404c8123004502562058050805b000c76580350059012e0258c01018e01c458b404b8106012c01a8eac80c706343da856900c5024e5648c0d018a0212046c1c70071022e95888d111f6206446788630ad21cdc1bd8f650376464c17681310dae0e6418b40898e2a0332031c06302661d8a03ec6731092241c48e80a50d4101ee90988d111f62064467886304361f0439b97852fc206ec8928f6506f644748c980b1022a5374177883b1072203c473813f0dce011e023956680c7484c46888190436035c09a81ba808f1c041d9921311a223ec469891b10b6204c46787c10a460cfca6893872b160a5caad86bb022a01ac3009483106220bc40788e710a6050437482f300fa5f8200ec7592dcd004602380110cd616e40e8801d00bf0064166401d8a9a00642254011808e1f2403d877d0ef61bd439e805f0022000c0314011808e01ec96c87c90ef61cf40e886d108c2007404985950022011c03d87c903a216e400e8093021200ec4e780030696317a008c77d0586112c00880a313be12b203dc093088e011c8c3800316c601bc0c04063808e461c00e8c3b0119017e02d801d0f92433c0f29642808f011c3358003008e017c2218773061e11ba02fc01d18bd011e18881d10f921dd439d849d003a4d54001849518bd00b60238fd6803b1bdc3e480932ba60744230802d140200740848afd02921394096805f062d00b623081d12ba600b4031807b0cd6017e31f836f0006017a031c30f005b0744ae987c901261df4b5c91470ef256ac21c84470e760b740a8802d023e018c8f991710271018e332865700c630ba02dc00300b500b6184800f005901ee3e4849d294a139436582dc80d319cc2b49448809f000c03b404982f2025a01ec0831d3d00b603780908007000c094802c80673a0c1388f2c805b001c00180510c8e006a001c02d277a01a45e0806900060aac0278ef900d2554404083910e824b7c1e18fa12bba1cca001c02d00d2001c04082ab0212053c00186f50dde1b94185831101de03d404f955100664b7cadc8165007a126c1a582532251000e034877d05560204016814f0212001c024830301ea027c0b2849700f611bc80c8f311f023fec8078fc70d82000c4be407b805a0aac0408109009201a40a780f502ca125c04f877d0606001c23780890c8a1d3c7de86e91216244c452888707d23fd47f78f2116863fc2024c0690efa0e741558081005a053c23780df000e0c0c897814322523c747e58fdb00923a72016c069005a003cb5883910dee529424f80810e9e0aac18783030116011485a800b04ea111403d809512ee1f742439172812b0aac0b4407b800e0fac05c807b2f2212a489d408b8556040427384e5007213e45ab80c901160ccc07a408b87d602e48fa91eb25a25e42016c02d01161bdc01d844509cd022e0458534809301247db402d811614d43a78069093e1bdcb58802d0116467a016c00720423ba480d830f0606170c7948fbf005a06cc1a9408b80d21bdc3e487750e7a1cec24e96b101020aac0e8808b0896118421a830f003a0b72045c10900760b7203dd1eb07d605e4007913a80d3001400782ab088e47f4050819080a32ccc018807b282500c60288d6723fa01446b380310036347c3e18069013a2ecc0458d4521fa05dc2d6408b80a211846b3406982da022c0348d1f00a2359c3e8809d01b2006cb1a918718d20dbc1c2839b01f901a6045809d00d2287450d801b0f86214443a88b3123635b404d80a91ab206540c9815d012a2e04b7686b921fa1d72054c09b1aa235b400d808b0ce60274428887122ca247411f88751236216c3e180d9076a01ac10980511ace0d3ca9c8d61199e044c0ad94d10d9e081418e85bf031e0d4a04dcd6d0036022c339809d10a221c48b2891d047e21d448d885b269a1f0c06c8213143a31646ac9539199e044c0ad94d104860ce436f820505fa189c412408b9ada006c03d8d1f00a2359c75a808b00622eca045c01b0c02027403d8d1f10a221cc41f88751236216c4098c9d00d20584038808b148643f46a2868f01e6026c667870102260c949c794670fd252da04dc1ab013a08c49ab8c6913b209f405982b4811705540ad815d199e3564388950e80f701448fe8d6680a3161c045807b00a1022e6b68ccf01160cfc599408b999e35b42c3809b193a022c11f95671665026e6b68587013601ee288807a8137) (q (ReplayFast.packedGroup 6 0x6c0009551000a010400c803d0f8200a2002c0010006002c00383cd03e60014016801f007209f400e803700a20004001937f00b200347e98055224a0022002c00300a2000400d8003000e0f3c3cd87970f320f340fa87b500163f4c022800500a9001e000800300164dfc02c800f070a0c3c188800d000e00b4028800100064dfc02c800d1fa6015401086dd2041001e0019485062617ec003400b8036000400195510a22002c0208019007a1f0400a400d800600441bd8034800b0004001801b26fe016411b800506ae433c02b80170862300c021400b8002000c2888537001a127c016800b007208fc02d400b8002000c9bf805906de0e14008800b0043000c00d85690046012403d80208047000c00d8569008e01340128023004d0036001800c8053148c00ac85d008a00b401f40118006006c0188033006a0054031803a801b0174005802b005e00340084009802e00840b1804c8003000400480290096000c0278e9d06820042014c0010105001e003802880bb001c03b405b800e108a02cc00716c501560038c3880a7001c02d4051800e4cca027c00701d501360038c308093001c56c4041800e320a01fc007187900f60038c868077001c5724035800e312a019c007139500c600389c8805f001c4dc402b800e26da012c0071361008e00389ae8043001c56d4019800e2b9a00bc007188d00560038c808027001c03c4011800e2b7a005c00718c50006000800b003208dc0038fd3001e3a7400184b926663184ad084f505e22b7c008834f133203fc018802127425b6a000c00b0032001c00a8f1d017e00042fd800300ee09a47ed8fcb297a003c13a84f51d3a171c7b58fcd2c5a39c489585e502ce21fc3eb840307c6313a005c007000609a400980191fa64ccc2c395a118c2127c274800b001e0c5474e80a71e39002e0058fd71fb63f2ca42800f1d3a00ac4754013800e000c2888023005e005c00986d7189e01e461a8c67017632d2009c007002a005c78e80250022008c0178189047e000c6348c4f0db6004c0058fdb1f960e044664025800e1444001935f002f001c011802f002d008e0038189047e000c03b86730032313c03c8adf22ce250200cc06f000f001c1188035004600cc7f4800f00320c547568eed1e5a3f5c0d88025025500ce00d8007046200d40078019062a00fc0278605006600f401d8e9c807b08c41388025007a39e201fc231001e008c01a8075001100f60d88058804b08c4bd68eca80470c44003c231006a012400a800b290a001c5408c19004a3fdc8158fd71d5a4074184806d100606a2003c049002a013400d8231006a002ca428a811832009403a86030082006401e800700ba012c01f8072800f0aac0038023110a220c47381cd0eae276c371403d807a3f6a024c04d046200d40078019001601447fb8f2d1fd240ac7eb8eed1d5a171c0d8804880a3006402682312f6e0f0c02c404f84620022026c2c904620e9c1cc805100124ad4b6d403380663c72020cff7233a3a8201ec2711d6100a61678028803f2d4c00f4039a10a007a01bc29b003d00be4e1801e805b240c00f401d84a2007a00bc0031875004e03b8079186a313c56f8c3b10a221641914009801247f4009804101562b240728013001201040018087182a02140288b59134a269c958808b009a2fe2009c08500062f6c00b800900820e7c01a801300ca3fa2009c009073e005c01a8041010e3064b288c1500a2019400e8012802f00246c8804e8013021400b802d0012088c60c8ac90096021c4a2887711fa21e4451880510ea204c4388345042a1f0c1d78041134a306c1c98bf908c2024c6068671248a11548b780390752023c035810f0e2e1bfc13381570305005e5ac804100a2002460c8ac90096021c1a28017289611846064017810e2b2402580091832251443c80170c8619044d389a5114620141a285870f860ebc34a802f039e118403384d30126303407c80af263100be43988fb10e20ebc39a808907f9005e025838108c200ba004c04101a6001402580030082021c004836f007a00dc5ee8c05002e2144438916500a5005e0cd829513ca005c5dd403d80962b241b48c18802f589400b9776801300f494f964f0b3e00140208009000d00f60018ac9007a23cc0c28083002a2d8201ecac9074a4ab40bf803c80a7017c13e828d230a007a020c0811592021c0208c190a46014c06096e911b621ec4a2805480a7010403095511592306429180870096016c31a8d251476014a030cac918320d1402ad551009501060088ac916b6000c5ee8d25183e04dc02095511a610106008964f0081013e0018bda809b49cc1c3815f003d0116b7488d700f9010e8c29321254d007e022801f04622f92013c37b00c5007e134801f15de2f940388054803f01140218399009a011401380430106007c1d08061009e3a0a030c043079a07d41e7879901063a742c380151d5226fc57993472ece1a94755404f9d3e06d4755401f97ca007c05e8aad02e62dda026d1a70085009e01383990085009e0219187004e2f942178caa808b000c616404380aa012c5f28aef010600fa020cfd3002a3c7201cc671113900a603f804f15c62b5c0348b62804305fc08140018086000400193bd007201140108311060e5ac40f4812518c2010463440018072335c0008003011a) (ReplayFast.packedGroup 0 0xc8fe80008007000c00980530006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33053 : (runProg 6 (evenMask 217) (s33053,get4 s33053 0) p33053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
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
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h88 h90 h92 h100 h102 h104 h110 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s33053 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3394,(R (R Z7537 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z750 79),(R Z4508 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),(R (R Z5258 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2658,(R Z6302 u92 92),Z2658,Z2658⟩⟩,⟨⟨(R Z190 u100 100),Z3633,Z7696,(R Z190 u100 100)⟩,⟨Z1026,Z4792,Z1026,Z1026⟩,⟨Z2108,(R Z5413 u124 124),Z2108,Z2108⟩,⟨(R u127 Z2837 127),Z6733,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3828,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1287 u81 81),(R Z4987 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2224,Z5683,Z2224,Z2224⟩,⟨(R u63 Z3025 63),(R Z6981 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z587,(R Z4108 u76 76),Z587,Z587⟩,⟨Z1516,Z5124,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5843,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3233 63),(R Z7332 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,(R (R Z7560 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z787 79),Z4624,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u38 38),(R Z5296 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2705 49),(R (R Z6382 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,(R Z7727 u110 110),(R u65 Z232 65)⟩,⟨(R Z1070 u81 81),Z4879,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2137,(R Z5492 u124 124),Z2137,Z2137⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6796 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3863,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1357,(R (R Z5010 u76 76) u124 124),Z1357,Z1357⟩,⟨Z2258,Z5728,Z2258,Z2258⟩,⟨Z3091,(R (R Z7085 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z657 79),Z4188,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1541,(R Z5146 u124 124),Z1541,Z1541⟩,⟨(R u49 Z2515 49),(R Z5872 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3531,Z7624,(R u82 (R u65 Z69 65) 82)⟩,⟨Z922,Z4692,Z922,Z922⟩,⟨(R u102 Z1960 102),(R (R Z5353 u36 36) u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2755,(R Z6519 u110 110),Z2755,Z2755⟩⟩,⟨⟨(R u102 Z282 102),Z3739,(R Z7814 u110 110),(R u102 Z282 102)⟩,⟨(R u82 Z1109 82),(R Z4920 u76 76),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2153,Z5607,Z2153,Z2153⟩,⟨(R u49 Z2932 49),(R Z6859 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3914,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1411,(R Z5044 u76 76),Z1411,Z1411⟩,⟨Z2314,(R (R Z5765 u36 36) u100 100),Z2314,Z2314⟩,⟨(R u127 Z3154 127),(R Z7116 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z696,Z4292,Z696,Z696⟩,⟨Z1618,Z5177,Z1618,Z1618⟩,⟨(R u49 Z2544 49),Z6051,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),(R (R (R Z7497 u24 24) u88 88) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3581,(R Z7673 u92 92),(R u65 Z129 65)⟩,⟨(R Z965 u81 81),(R (R (R Z4741 u36 36) u76 76) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5376 u36 36) u100 100),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u102 Z2793 102),Z6619,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3769,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1174,(R Z4945 u76 76),Z1174,Z1174⟩,⟨(R Z2185 u110 110),(R Z5648 u124 124),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z2986,(R (R Z6949 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z531 15),Z4032,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,Z5075,Z1490,Z1490⟩,⟨Z2355,(R (R Z5782 u36 36) u100 100),Z2355,Z2355⟩,⟨Z3200,Z7165,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),(R Z4364 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5207,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),Z6127,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,(R (R Z7514 u24 24) u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u1 Z12 1)⟩,⟨Z758,(R (R Z4560 u36 36) u100 100),Z758,Z758⟩,⟨Z1808,(R Z5266 u124 124),Z1808,Z1808⟩,⟨(R Z2670 u36 36),Z6338,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z194,Z3641,Z7702,Z194⟩,⟨Z1046,(R Z4836 u124 124),Z1046,Z1046⟩,⟨Z2115,Z5432,Z2115,Z2115⟩,⟨(R u127 Z2847 127),Z6742,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u104 Z392 104),Z3832,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z4991 u76 76),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2237,(R Z5703 u124 124),Z2237,Z2237⟩,⟨(R u127 Z3056 127),(R Z6988 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,⟨Z1529,(R (R Z5128 u36 36) u100 100),Z1529,Z1529⟩,⟨(R Z2475 u40 40),(R Z5850 u124 124),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3238 63),Z7351,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R (R Z7564 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z794 79),Z4640,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1900 102),(R Z5310 u124 124),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2719 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3703,Z7731,(R u65 Z239 65)⟩,⟨(R Z1075 u81 81),Z4894,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2141,Z5503,Z2141,Z2141⟩,⟨(R u104 Z2891 104),(R (R Z6801 u24 24) u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3873,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1382,(R (R (R Z5015 u36 36) u76 76) u100 100),Z1382,Z1382⟩,⟨(R Z2268 u36 36),Z5737,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3095,(R (R Z7090 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨Z669,Z4228,Z669,Z669⟩,⟨(R u90 Z1545 90),(R (R Z5151 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2526 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R Z7431 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,(R Z7638 u92 92),(R u1 Z89 1)⟩,⟨Z940,Z4708,Z940,Z940⟩,⟨(R u102 Z1969 102),Z5360,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2774 u38 38),Z6547,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3747,(R Z7839 u110 110),(R u102 Z288 102)⟩,⟨(R u82 Z1120 82),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2164,(R (R Z5613 u36 36) u100 100),Z2164,Z2164⟩,⟨(R u113 Z2947 113),(R Z6880 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3962,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1418 u26 26),(R (R Z5052 u76 76) u124 124),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2339,(R (R Z5769 u36 36) u100 100),Z2339,Z2339⟩,⟨(R u127 Z3165 127),Z7123,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z708,(R Z4305 u124 124),Z708,Z708⟩,⟨(R Z1630 u24 24),(R Z5185 u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2568 113),Z6071,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3293 127),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z146,Z3594,(R Z7680 u92 92),Z146⟩,⟨Z970,Z4753,Z970,Z970⟩,⟨(R u104 (R u102 Z2070 102) 104),(R (R Z5381 u36 36) u100 100),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u102 Z2798 102),(R Z6675 u110 110),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3793,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R Z4953 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,(R (R Z5653 u36 36) u100 100),Z2189,Z2189⟩,⟨(R Z2990 u26 26),(R (R Z6954 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4048,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1496,Z5083,Z1496,Z1496⟩,⟨Z2364,(R (R (R Z5786 u36 36) u100 100) u124 124),Z2364,Z2364⟩,⟨Z3210,(R (R Z7307 u24 24) u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z734 15),Z4440,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5235,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2622 113),Z6147,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3328,(R (R Z7519 u24 24) u88 88),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,(R (R Z7552 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u15 Z762 15),(R (R Z4576 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1812 u100 100),(R (R Z5271 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6358 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3649,Z7711,(R u1 Z206 1)⟩,⟨Z1053,Z4855,Z1053,Z1053⟩,⟨Z2122,(R (R Z5465 u36 36) u100 100),Z2122,Z2122⟩,⟨Z2855,(R Z6775 u110 110),Z2855,Z2855⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z4999 u76 76),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2242,(R (R Z5709 u36 36) u100 100),Z2242,Z2242⟩,⟨(R u127 Z3063 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4152 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 Z1533 90),Z5135,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2479 u40 40),(R Z5862 u124 124),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3244 63),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R Z7576 u92 92),(R u1 Z44 1)⟩,⟨(R u90 (R u82 Z901 82) 90),Z4656,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨(R u102 Z1907 102),Z5340,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2733 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z258,Z3718,Z7761,Z258⟩,⟨Z1086,(R Z4909 u76 76),Z1086,Z1086⟩,⟨Z2145,Z5593,Z2145,Z2145⟩,⟨(R u104 Z2902 104),(R (R Z6805 u24 24) u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z459,Z3877,Z459,Z459⟩,⟨(R Z1392 u92 92),(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5748 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u63 Z3125 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z688,Z4263,Z688,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6015 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,Z7456,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3557,(R Z7642 u92 92),(R u1 Z104 1)⟩,⟨Z950,(R Z4724 u124 124),Z950,Z950⟩,⟨Z1990,Z5365,Z1990,Z1990⟩,⟨(R Z2779 u38 38),Z6559,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z294,Z3759,Z7848,Z294⟩,⟨Z1141,(R Z4934 u76 76),Z1141,Z1141⟩,⟨Z2171,Z5628,Z2171,Z2171⟩,⟨(R u113 Z2956 113),Z6890,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3988,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1465,(R (R Z5056 u76 76) u124 124),Z1465,Z1465⟩,⟨(R Z2343 u110 110),(R (R Z5773 u36 36) u100 100),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3182,(R Z7133 u110 110),Z3182,Z3182⟩⟩,⟨⟨Z718,Z4324,Z718,Z718⟩,⟨(R Z1656 u88 88),Z5189,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2572 113),Z6091,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3300 127),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z158,Z3614,(R Z7685 u92 92),Z158⟩,⟨Z990,Z4761,Z990,Z990⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5400,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u63 Z2814 63),Z6702,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),(R Z4959 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2204,Z5660,Z2204,Z2204⟩,⟨(R u90 Z3001 90),(R (R Z6958 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z568,(R Z4072 u76 76),Z568,Z568⟩,⟨Z1502,Z5087,Z1502,Z1502⟩,⟨(R Z2372 u38 38),Z5819,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3218,(R (R Z7311 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z741 15),(R Z4464 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1737 u38 38),Z5244,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2633 113),Z6159,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,(R (R Z7525 u24 24) u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R (R Z7556 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,(R (R (R Z5275 u36 36) u100 100) u124 124),Z1817,Z1817⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z6370 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3665,Z7722,(R u65 Z221 65)⟩,⟨Z1063,(R (R Z4864 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2133,(R (R Z5470 u36 36) u100 100),Z2133,Z2133⟩,⟨(R Z2880 u40 40),Z6787,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3858,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1341,(R Z5004 u76 76),Z1341,Z1341⟩,⟨Z2249,(R (R Z5713 u36 36) u100 100),Z2249,Z2249⟩,⟨Z3085,(R Z7078 u110 110),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z646 79),Z4172,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1537 90),Z5140,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u49 Z2509 49),(R Z5868 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3522,(R Z7584 u110 110),(R u65 Z65 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z4676,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5348,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2744 113),(R (R Z6479 u92 92) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3729,Z7788,(R Z272 u38 38)⟩,⟨(R Z1100 u24 24),(R Z4916 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2149,(R (R Z5598 u36 36) u100 100),Z2149,Z2149⟩,⟨(R u49 Z2920 49),(R Z6827 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z480 u26 26),Z3881,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1401,(R Z5038 u76 76),Z1401,Z1401⟩,⟨Z2295,(R (R Z5761 u36 36) u100 100),Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R Z7107 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z692,(R (R Z4275 u36 36) u100 100),Z692,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5169,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),Z6039,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R Z7649 u92 92),(R u65 Z118 65)⟩,⟨Z961,(R Z4733 u76 76),Z961,Z961⟩,⟨(R u104 Z2006 104),(R Z5371 u124 124),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2788,Z6595,Z2788,Z2788⟩⟩,⟨⟨(R u15 Z308 15),Z3763,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),(R Z4939 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2178,Z5642,Z2178,Z2178⟩,⟨Z2966,(R (R Z6932 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4012 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1471,(R (R Z5063 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2349,(R (R Z5778 u36 36) u100 100),Z2349,Z2349⟩,⟨Z3196,(R Z7159 u110 110),Z3196,Z3196⟩⟩,⟨⟨(R Z722 u110 110),Z4348,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5197,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6114 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3319,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z173,Z3618,Z7689,Z173⟩,⟨(R u82 Z1012 82),Z4777,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2096,Z5408,Z2096,Z2096⟩,⟨(R u63 Z2824 63),(R (R Z6717 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z354,Z3817,Z354,Z354⟩,⟨(R u90 Z1265 90),(R Z4979 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2217,(R (R Z5668 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u90 Z3011 90),(R Z6977 u92 92),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z579,(R Z4092 u76 76),Z579,Z579⟩,⟨Z1509,Z5115,Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5828,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u110 110),(R (R (R Z7316 u24 24) u88 88) u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z745 79),Z4492,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1762 u100 100),(R (R Z5248 u36 36) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2645,(R Z6279 u110 110),Z2645,Z2645⟩,⟨Z3378,(R (R Z7529 u24 24) u88 88),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3395,(R (R Z7538 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),Z4512,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),Z5261,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2660,Z6306,Z2660,Z2660⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3635,Z7697,(R (R Z191 u76 76) u100 100)⟩,⟨Z1027,Z4795,Z1027,Z1027⟩,⟨Z2110,Z5414,Z2110,Z2110⟩,⟨(R u127 Z2840 127),(R (R Z6734 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u104 Z383 104),Z3829,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z4988 u76 76),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2225,Z5688,Z2225,Z2225⟩,⟨(R u63 Z3031 63),Z6982,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z588,(R Z4112 u76 76),Z588,Z588⟩,⟨Z1520,(R Z5125 u124 124),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5846,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3234 63),Z7348,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3464,(R (R (R Z7561 u24 24) u88 88) u110 110),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z788 79),Z4628,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1896 u38 38),Z5297,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2706 49),(R (R Z6384 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,(R Z7728 u110 110),(R u65 Z233 65)⟩,⟨(R Z1071 u81 81),(R Z4887 u124 124),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2138,Z5493,Z2138,Z2138⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6797 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z441 65),Z3864,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1362,(R Z5011 u76 76),Z1362,Z1362⟩,⟨Z2261,(R Z5730 u124 124),Z2261,Z2261⟩,⟨Z3092,(R (R Z7086 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z658 79),Z4208,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,Z5147,Z1542,Z1542⟩,⟨(R u49 Z2518 49),Z5955,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3254 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,Z7625,(R u65 Z70 65)⟩,⟨Z935,Z4696,Z935,Z935⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5355,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2764,Z6522,Z2764,Z2764⟩⟩,⟨⟨(R u102 Z283 102),Z3742,Z7834,(R u102 Z283 102)⟩,⟨Z1111,(R Z4921 u76 76),Z1111,Z1111⟩,⟨Z2154,(R (R Z5609 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u113 Z2940 113),(R Z6870 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3946,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1412,(R Z5047 u76 76),Z1412,Z1412⟩,⟨Z2318,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z7119,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z697,Z4296,Z697,Z697⟩,⟨(R Z1627 u24 24),Z5178,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2546 49),Z6059,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R (R Z7498 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,(R (R Z7674 u92 92) u110 110),(R u65 Z130 65)⟩,⟨(R Z966 u81 81),(R Z4747 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5378 u36 36) u100 100),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u102 Z2795 102),Z6623,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3771,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z4948 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2186,Z5649,Z2186,Z2186⟩,⟨(R Z2987 u26 26),(R (R Z6950 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),Z4036,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,(R (R Z5078 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2358,(R (R Z5783 u36 36) u100 100),Z2358,Z2358⟩,⟨Z3201,Z7166,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),Z4368,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5209,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),Z6131,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R (R Z7516 u24 24) u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,(R (R Z7543 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R u15 Z759 15),(R (R Z4564 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,Z5267,Z1809,Z1809⟩,⟨(R Z2671 u36 36),Z6343,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u1 Z199 1),Z3642,Z7707,(R u1 Z199 1)⟩,⟨Z1048,(R (R Z4839 u36 36) u100 100),Z1048,Z1048⟩,⟨Z2116,(R Z5441 u124 124),Z2116,Z2116⟩,⟨(R u127 Z2849 127),(R Z6744 u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 Z394 104),Z3842,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2238,Z5704,Z2238,Z2238⟩,⟨(R u127 Z3057 127),Z6989,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4132,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1530,Z5130,Z1530,Z1530⟩,⟨(R Z2476 u40 40),(R Z5852 u124 124),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3239 63),Z7389,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3500,(R (R Z7565 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4644 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5312 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2727 113),(R (R Z6393 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,Z3704,Z7754,Z244⟩,⟨Z1076,(R Z4904 u76 76),Z1076,Z1076⟩,⟨Z2142,(R Z5504 u124 124),Z2142,Z2142⟩,⟨Z2896,(R (R (R Z6802 u24 24) u88 88) u110 110),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z450 65),Z3874,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1388 u92 92),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2269,(R Z5741 u124 124),Z2269,Z2269⟩,⟨Z3096,(R (R (R Z7091 u24 24) u88 88) u110 110),Z3096,Z3096⟩⟩,⟨⟨Z671,Z4236,Z671,Z671⟩,⟨Z1546,(R (R Z5152 u36 36) u100 100),Z1546,Z1546⟩,⟨(R u113 Z2527 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R Z7433 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3543,(R (R Z7639 u92 92) u110 110),(R u1 Z91 1)⟩,⟨Z941,Z4712,Z941,Z941⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5361 u124 124),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2776 u38 38),Z6551,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z289 102),Z3749,(R Z7844 u110 110),(R u102 Z289 102)⟩,⟨(R u82 Z1121 82),(R Z4930 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2165,(R (R Z5614 u36 36) u100 100),Z2165,Z2165⟩,⟨(R u113 Z2952 113),Z6881,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u90 Z502 90),(R Z3966 u124 124),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1447,(R Z5053 u76 76),Z1447,Z1447⟩,⟨Z2340,(R (R Z5770 u36 36) u100 100),Z2340,Z2340⟩,⟨(R u127 Z3166 127),(R Z7124 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z709,(R Z4307 u124 124),Z709,Z709⟩,⟨(R Z1631 u24 24),Z5186,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2569 113),Z6079,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z152,Z3595,(R (R Z7682 u92 92) u110 110),Z152⟩,⟨Z978,Z4756,Z978,Z978⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5390,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2799 102),(R Z6691 u110 110),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1181,(R Z4954 u76 76),Z1181,Z1181⟩,⟨Z2191,Z5655,Z2191,Z2191⟩,⟨(R Z2991 u26 26),(R (R (R Z6955 u24 24) u88 88) u110 110),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4052 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1497,Z5084,Z1497,Z1497⟩,⟨Z2367,(R (R Z5787 u36 36) u100 100),Z2367,Z2367⟩,⟨Z3212,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z735 15),Z4444,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5236,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2623 113),Z6151,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3351,(R (R Z7520 u24 24) u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u65 Z21 65)⟩,⟨(R u15 Z763 15),(R (R Z4577 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1813 u100 100),(R (R Z5272 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2695 u124 124),(R (R Z6362 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u1 Z207 1),Z3651,Z7718,(R u1 Z207 1)⟩,⟨Z1057,(R Z4857 u124 124),Z1057,Z1057⟩,⟨Z2125,(R (R Z5466 u36 36) u100 100),Z2125,Z2125⟩,⟨Z2859,Z6777,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z408 1),Z3848,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1333 90),(R (R Z5000 u76 76) u124 124),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2245,(R (R Z5710 u36 36) u100 100),Z2245,Z2245⟩,⟨(R Z3068 u124 124),Z7063,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z634 15),Z4160,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1534,(R Z5136 u124 124),Z1534,Z1534⟩,⟨(R u104 Z2497 104),Z5863,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3245 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3506,Z7578,(R u65 Z62 65)⟩,⟨(R u82 Z903 82),Z4660,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1911,Z5341,Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z261,Z3719,Z7762,Z261⟩,⟨Z1096,(R Z4910 u76 76),Z1096,Z1096⟩,⟨Z2146,Z5594,Z2146,Z2146⟩,⟨(R Z2907 u88 88),(R Z6818 u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z460,Z3878,Z460,Z460⟩,⟨Z1393,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1393,Z1393⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z5749,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3126 63),Z7101,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z689,Z4264,Z689,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5156 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z6018,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),Z7478,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3559,(R Z7646 u92 92),(R u65 Z115 65)⟩,⟨Z951,Z4728,Z951,Z951⟩,⟨(R Z2001 u40 40),Z5366,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2781,Z6563,Z2781,Z2781⟩⟩,⟨⟨Z300,Z3760,Z7852,Z300⟩,⟨Z1148,(R (R Z4935 u76 76) u124 124),Z1148,Z1148⟩,⟨Z2172,(R Z5630 u124 124),Z2172,Z2172⟩,⟨(R u113 Z2958 113),Z6896,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3992,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1467,Z5060,Z1467,Z1467⟩,⟨(R Z2344 u110 110),(R (R Z5775 u36 36) u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3188,Z7135,Z3188,Z3188⟩⟩,⟨⟨(R Z719 u110 110),(R (R Z4332 u36 36) u100 100),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5190 u124 124),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2573 113),Z6095,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R Z3316 u124 124),(R (R (R Z7507 u24 24) u88 88) u92 92),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3615,(R Z7686 u92 92),(R Z163 u36 36)⟩,⟨(R u82 Z999 82),Z4764,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2083,(R Z5401 u124 124),Z2083,Z2083⟩,⟨(R u63 Z2815 63),Z6703,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3813,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),(R Z4962 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2211,(R Z5661 u124 124),Z2211,Z2211⟩,⟨Z3008,(R Z6959 u92 92),Z3008,Z3008⟩⟩,⟨⟨Z569,(R Z4076 u76 76),Z569,Z569⟩,⟨Z1503,Z5094,Z1503,Z1503⟩,⟨(R Z2373 u38 38),Z5822,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3221,(R (R Z7312 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z742 79),Z4468,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1755 102),(R Z5245 u124 124),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2634 113),Z6163,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,(R (R Z7526 u24 24) u88 88),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R (R Z4585 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R (R Z5276 u36 36) u100 100),Z1871,Z1871⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z6371 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3666,(R Z7723 u110 110),(R u65 Z225 65)⟩,⟨Z1064,(R (R Z4865 u36 36) u100 100),Z1064,Z1064⟩,⟨Z2134,(R (R (R Z5471 u36 36) u100 100) u124 124),Z2134,Z2134⟩,⟨(R Z2881 u24 24),(R (R Z6793 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3860,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R Z5006 u76 76),Z1343,Z1343⟩,⟨Z2252,(R (R Z5714 u36 36) u100 100),Z2252,Z2252⟩,⟨Z3086,Z7081,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z647 79),Z4176,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1538 90),Z5141,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2510 49),(R Z5869 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R (R Z7406 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3524,Z7585,(R u65 Z66 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z4680,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5350 u124 124),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2745 113),(R Z6482 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3732,Z7789,(R Z273 u38 38)⟩,⟨(R Z1101 u18 18),(R Z4917 u76 76),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2150,Z5600,Z2150,Z2150⟩,⟨(R u49 Z2921 49),Z6837,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z481,Z3882,Z481,Z481⟩,⟨Z1402,(R Z5039 u76 76),Z1402,Z1402⟩,⟨Z2300,(R (R Z5762 u36 36) u100 100),Z2300,Z2300⟩,⟨(R u127 Z3151 127),(R Z7113 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,(R (R Z4276 u36 36) u100 100),Z693,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5173,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6043,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3269 63),(R (R Z7493 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3575,(R Z7650 u92 92),(R u65 Z126 65)⟩,⟨Z962,(R Z4734 u76 76),Z962,Z962⟩,⟨(R u104 Z2009 104),Z5372,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u102 Z2789 102),Z6607,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3764,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,(R Z4940 u76 76),Z1167,Z1167⟩,⟨Z2182,Z5643,Z2182,Z2182⟩,⟨Z2976,(R (R Z6946 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z518 15),Z4020,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1478,Z5069,Z1478,Z1478⟩,⟨Z2351,(R (R Z5779 u36 36) u100 100),Z2351,Z2351⟩,⟨Z3197,Z7161,Z3197,Z3197⟩⟩,⟨⟨(R Z723 u110 110),Z4352,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5198 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6115 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3320,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z179,Z3619,Z7691,Z179⟩,⟨(R (R Z1021 u88 88) u92 92),Z4780,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2104,(R Z5410 u124 124),Z2104,Z2104⟩,⟨(R u63 Z2826 63),(R Z6719 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3820,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u90 Z1267 90),(R Z4980 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2218,(R (R Z5669 u36 36) u100 100),Z2218,Z2218⟩,⟨(R Z3012 u124 124),(R (R Z6978 u92 92) u110 110),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z580,(R Z4096 u76 76),Z580,Z580⟩,⟨Z1510,Z5116,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5832,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u110 110),(R (R Z7317 u24 24) u88 88),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z747 79),Z4496,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z5254,Z1765,Z1765⟩,⟨Z2647,Z6287,Z2647,Z2647⟩,⟨Z3380,(R (R Z7530 u24 24) u88 88),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3397,(R (R Z7540 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R (R Z4516 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1789 u36 36),Z5264,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2665,Z6311,Z2665,Z2665⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3637,Z7700,(R (R Z192 u76 76) u100 100)⟩,⟨Z1037,(R (R Z4803 u36 36) u100 100),Z1037,Z1037⟩,⟨Z2112,(R Z5415 u124 124),Z2112,Z2112⟩,⟨(R u127 Z2841 127),(R Z6736 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u104 Z386 104),Z3830,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1320 90),(R (R Z4989 u76 76) u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2230,Z5692,Z2230,Z2230⟩,⟨(R u63 Z3036 63),Z6986,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z590,(R (R Z4116 u76 76) u124 124),Z590,Z590⟩,⟨(R u90 Z1527 90),Z5126,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5847,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7349 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z35,Z3465,(R (R (R Z7562 u24 24) u88 88) u110 110),Z35⟩,⟨(R u79 Z792 79),Z4632,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1897,(R Z5308 u124 124),Z1897,Z1897⟩,⟨(R u49 Z2707 49),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,(R Z7729 u110 110),(R u65 Z237 65)⟩,⟨(R Z1072 u81 81),Z4888,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2139,Z5495,Z2139,Z2139⟩,⟨Z2886,(R (R Z6798 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R (R (R Z5013 u36 36) u76 76) u100 100),Z1364,Z1364⟩,⟨(R Z2263 u36 36),Z5732,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3093,(R (R Z7087 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4213 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1543 90),(R (R Z5149 u36 36) u100 100),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2524 49),Z5959,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R Z7411 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3538,(R Z7629 u110 110),(R u82 (R u65 Z71 65) 82)⟩,⟨Z937,Z4700,Z937,Z937⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5356,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2766,Z6535,Z2766,Z2766⟩⟩,⟨⟨(R u102 Z286 102),Z3745,Z7835,(R u102 Z286 102)⟩,⟨Z1112,(R Z4922 u76 76),Z1112,Z1112⟩,⟨Z2155,(R (R Z5610 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u113 Z2943 113),Z6873,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z491 90),Z3950,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1413,(R Z5050 u76 76),Z1413,Z1413⟩,⟨Z2319,(R (R Z5767 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z7120,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z702,Z4300,Z702,Z702⟩,⟨(R Z1628 u24 24),Z5182,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2547 49),Z6063,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),(R (R Z7499 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z139,Z3591,(R (R Z7678 u92 92) u110 110),Z139⟩,⟨(R Z967 u81 81),(R (R Z4749 u76 76) u124 124),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5379 u36 36) u100 100),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u102 Z2796 102),(R Z6659 u110 110),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3773,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R (R Z4950 u76 76) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2187 u110 110),(R Z5650 u124 124),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z2988 u26 26),(R (R Z6951 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z4040,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1494,Z5080,Z1494,Z1494⟩,⟨Z2360,(R (R (R Z5784 u36 36) u100 100) u124 124),Z2360,Z2360⟩,⟨Z3203,(R Z7169 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z731 15),Z4428,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5212 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6135,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3326,(R (R Z7517 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R (R Z7544 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R (R Z4568 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1810,(R (R Z5269 u36 36) u100 100),Z1810,Z1810⟩,⟨Z2680,(R (R Z6350 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z200 1),Z3644,(R Z7708 u110 110),(R u1 Z200 1)⟩,⟨Z1051,Z4848,Z1051,Z1051⟩,⟨Z2119,(R (R Z5454 u36 36) u100 100),Z2119,Z2119⟩,⟨(R u127 Z2850 127),Z6746,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 Z397 104),Z3843,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u90 Z1324 90),(R Z4997 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2240,(R Z5705 u124 124),Z2240,Z2240⟩,⟨(R u127 Z3061 127),(R Z7027 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4140,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1531 90),Z5131,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2477,Z5857,Z2477,Z2477⟩,⟨(R u63 Z3241 63),Z7395,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3501,(R (R Z7566 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4648,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1905 102),(R (R Z5317 u36 36) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2731 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,Z3706,Z7757,Z247⟩,⟨Z1084,(R Z4906 u76 76),Z1084,Z1084⟩,⟨Z2143,Z5587,Z2143,Z2143⟩,⟨(R u104 Z2897 104),(R (R Z6803 u24 24) u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3875,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1389 u92 92),(R (R (R Z5017 u36 36) u76 76) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2289 u100 100) u124 124),Z5743,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3097,(R (R Z7092 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨Z677,Z4256,Z677,Z677⟩,⟨Z1550,(R (R Z5153 u36 36) u100 100),Z1550,Z1550⟩,⟨(R u113 Z2528 113),Z5991,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),Z7443,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,(R Z7640 u92 92),(R u1 Z92 1)⟩,⟨Z948,(R Z4716 u124 124),Z948,Z948⟩,⟨Z1977,Z5362,Z1977,Z1977⟩,⟨(R Z2777 u38 38),(R Z6555 u110 110),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3756,Z7846,(R u102 Z291 102)⟩,⟨(R Z1126 u88 88),(R Z4931 u76 76),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2166,(R (R (R Z5615 u36 36) u100 100) u124 124),Z2166,Z2166⟩,⟨(R u113 Z2953 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z503,(R Z3976 u76 76),Z503,Z503⟩,⟨Z1452,(R (R Z5054 u76 76) u124 124),Z1452,Z1452⟩,⟨Z2341,(R (R Z5771 u36 36) u100 100),Z2341,Z2341⟩,⟨Z3175,Z7131,Z3175,Z3175⟩⟩,⟨⟨Z711,(R Z4308 u124 124),Z711,Z711⟩,⟨(R (R Z1653 u88 88) u92 92),Z5187,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2570 113),Z6083,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3298 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z153,Z3596,(R (R Z7683 u92 92) u110 110),Z153⟩,⟨Z979,Z4757,Z979,Z979⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5393,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2801,(R Z6695 u110 110),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z341 79),Z3799,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,(R Z4955 u76 76),Z1235,Z1235⟩,⟨Z2193,Z5656,Z2193,Z2193⟩,⟨Z2997,(R (R Z6956 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z562 u76 76),(R Z4060 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1499,Z5085,Z1499,Z1499⟩,⟨(R Z2369 u38 38),(R (R (R Z5788 u36 36) u100 100) u124 124),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3214,(R (R Z7309 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z736 15),Z4452,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5237 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),(R Z6155 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3352,(R (R Z7521 u24 24) u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R (R Z7554 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z764 15),(R (R Z4579 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1814 u100 100),(R (R Z5273 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2696 u100 100),(R (R Z6363 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3661,(R Z7719 u110 110),(R u1 Z211 1)⟩,⟨Z1058,(R (R Z4861 u36 36) u100 100),Z1058,Z1058⟩,⟨Z2130,(R (R Z5467 u36 36) u100 100),Z2130,Z2130⟩,⟨Z2860,(R (R Z6779 u24 24) u88 88),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z414 1),Z3849,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5001 u76 76),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2246,(R (R Z5711 u36 36) u100 100),Z2246,Z2246⟩,⟨Z3073,(R (R Z7068 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z643,Z4164,Z643,Z643⟩,⟨Z1535,Z5137,Z1535,Z1535⟩,⟨(R u104 Z2498 104),(R Z5864 u124 124),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3247 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3517,Z7582,(R u65 Z63 65)⟩,⟨(R u90 (R u82 Z904 82) 90),Z4664,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z1923,(R (R Z5342 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R Z6435 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3722,(R Z7765 u110 110),(R Z269 u38 38)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R (R Z4911 u36 36) u76 76) u100 100),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z2147,(R Z5596 u124 124),Z2147,Z2147⟩,⟨Z2912,(R Z6819 u92 92),Z2912,Z2912⟩⟩,⟨⟨Z470,Z3879,Z470,Z470⟩,⟨Z1399,(R Z5032 u76 76),Z1399,Z1399⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z5751,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3127 63),(R Z7103 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,Z4268,Z690,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5165,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6023,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z7485 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,(R Z7647 u92 92),(R u65 Z116 65)⟩,⟨Z952,(R Z4729 u124 124),Z952,Z952⟩,⟨(R Z2002 u40 40),Z5369,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u102 Z2782 102),(R Z6587 u110 110),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3761,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1151 u24 24),(R Z4936 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2176,(R Z5636 u124 124),Z2176,Z2176⟩,⟨Z2961,(R (R Z6918 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z512,Z4000,Z512,Z512⟩,⟨Z1468,Z5061,Z1468,Z1468⟩,⟨(R Z2345 u110 110),(R (R Z5776 u36 36) u100 100),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3194,(R Z7148 u110 110),Z3194,Z3194⟩⟩,⟨⟨(R Z720 u110 110),Z4340,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1659,(R Z5192 u124 124),Z1659,Z1659⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6107,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3317,(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3616,(R Z7687 u92 92),(R Z164 u36 36)⟩,⟨(R u82 Z1000 82),Z4771,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2084,Z5402,Z2084,Z2084⟩,⟨(R u63 Z2820 63),Z6706,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z349,Z3814,Z349,Z349⟩,⟨(R u90 Z1262 90),(R (R Z4964 u76 76) u124 124),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2212,Z5662,Z2212,Z2212⟩,⟨(R u90 Z3009 90),(R Z6971 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z573,(R Z4080 u76 76),Z573,Z573⟩,⟨Z1504,Z5099,Z1504,Z1504⟩,⟨(R Z2374 u38 38),Z5824,(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R Z3224 u110 110),(R (R Z7314 u24 24) u88 88),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4476 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1756 102),Z5246,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2635 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3372,(R (R (R Z7527 u24 24) u88 88) u110 110),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R (R Z7558 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R (R Z4587 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1892 u38 38),(R Z5290 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2700,(R (R Z6378 u24 24) u88 88),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3668,Z7724,(R u65 Z226 65)⟩,⟨Z1065,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1065,Z1065⟩,⟨Z2135,(R (R Z5472 u36 36) u100 100),Z2135,Z2135⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6794 u24 24) u88 88) u92 92),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,(R Z5008 u76 76),Z1355,Z1355⟩,⟨Z2254,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2254,Z2254⟩,⟨Z3087,(R (R (R Z7083 u24 24) u88 88) u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),Z4180,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1539 90),Z5144,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2511 49),Z5870,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3527,Z7596,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4684,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u102 Z1956 102),Z5351,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2750,Z6495,Z2750,Z2750⟩⟩,⟨⟨Z275,Z3733,(R Z7793 u110 110),Z275⟩,⟨(R u82 Z1107 82),(R Z4918 u76 76),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2151,Z5604,Z2151,Z2151⟩,⟨(R u49 Z2929 49),Z6846,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3885,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1403,(R (R Z5040 u76 76) u124 124),Z1403,Z1403⟩,⟨Z2312,(R (R Z5763 u36 36) u100 100),Z2312,Z2312⟩,⟨(R u127 Z3152 127),(R (R Z7114 u92 92) u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z694,Z4284,Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5174,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R (R Z7495 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3578,(R Z7665 u92 92),(R u65 Z127 65)⟩,⟨Z963,(R Z4738 u76 76),Z963,Z963⟩,⟨(R u104 Z2010 104),(R (R Z5374 u36 36) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2790,Z6611,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z315 15),Z3765,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1168,(R Z4941 u76 76),Z1168,Z1168⟩,⟨(R Z2183 u110 110),Z5646,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z2977,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z519 15),Z4024,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1481,(R Z5071 u124 124),Z1481,Z1481⟩,⟨Z2352,(R (R Z5780 u36 36) u100 100),Z2352,Z2352⟩,⟨Z3198,(R Z7163 u110 110),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),Z4356,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5204,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,Z6119,Z2594,Z2594⟩,⟨Z3321,(R (R Z7512 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3620,(R Z7693 u110 110),(R Z188 u76 76)⟩,⟨Z1023,(R Z4782 u124 124),Z1023,Z1023⟩,⟨Z2105,Z5411,Z2105,Z2105⟩,⟨Z2829,Z6726,Z2829,Z2829⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3823,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u90 Z1268 90),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2219,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2219,Z2219⟩,⟨(R u63 Z3019 63),(R Z6979 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z581,(R Z4100 u76 76),Z581,Z581⟩,⟨Z1514,Z5122,Z1514,Z1514⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5833 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u110 110),(R (R Z7318 u24 24) u88 88),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z748 79),Z4500,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1783,(R Z5256 u124 124),Z1783,Z1783⟩,⟨Z2652,(R (R Z6294 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3392,(R (R Z7534 u24 24) u88 88),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3399,(R (R Z7541 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z4548 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1791,Z5265,Z1791,Z1791⟩,⟨(R Z2668 u36 36),Z6326,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3639,(R Z7701 u110 110),(R (R Z193 u76 76) u100 100)⟩,⟨Z1038,Z4827,Z1038,Z1038⟩,⟨Z2113,(R Z5417 u124 124),Z2113,Z2113⟩,⟨(R u127 Z2846 127),Z6737,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z390,Z3831,Z390,Z390⟩,⟨(R u90 Z1321 90),(R Z4990 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2236,Z5694,Z2236,Z2236⟩,⟨(R u63 Z3037 63),Z6987,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z591,(R Z4120 u76 76),Z591,Z591⟩,⟨Z1528,Z5127,Z1528,Z1528⟩,⟨Z2454,Z5849,Z2454,Z2454⟩,⟨(R u63 Z3237 63),Z7350,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3467,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u1 Z36 1)⟩,⟨(R u79 Z793 79),Z4636,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1899 102),Z5309,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2718 49),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3701,Z7730,(R u65 Z238 65)⟩,⟨(R Z1074 u81 81),Z4890,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2140,(R Z5497 u124 124),Z2140,Z2140⟩,⟨(R u104 Z2888 104),(R (R Z6800 u24 24) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R (R (R Z5014 u36 36) u76 76) u100 100),Z1366,Z1366⟩,⟨(R Z2264 u36 36),(R Z5736 u124 124),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3094,(R (R Z7089 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4215 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1544 90),(R (R Z5150 u36 36) u100 100),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u113 Z2525 113),Z5970,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),(R Z7424 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3540,(R Z7633 u92 92),Z88⟩,⟨Z939,(R Z4704 u124 124),Z939,Z939⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5359,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2768,Z6539,Z2768,Z2768⟩⟩,⟨⟨Z287,Z3746,Z7836,Z287⟩,⟨(R u82 Z1119 82),(R Z4924 u76 76),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2156,(R (R Z5611 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u113 Z2946 113),Z6876,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z492,Z3954,Z492,Z492⟩,⟨Z1414,(R Z5051 u76 76),Z1414,Z1414⟩,⟨Z2338,(R (R Z5768 u36 36) u100 100),Z2338,Z2338⟩,⟨(R u127 Z3164 127),Z7122,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z705,Z4304,Z705,Z705⟩,⟨Z1629,Z5183,Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z6067,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z141,Z3593,(R Z7679 u92 92),Z141⟩,⟨(R Z969 u81 81),Z4751,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2065 104),(R (R (R Z5380 u36 36) u100 100) u124 124),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2797,Z6667,Z2797,Z2797⟩⟩,⟨⟨(R u79 Z334 79),Z3774,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z4951 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2188 u110 110),(R Z5652 u124 124),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z2989 u26 26),(R (R Z6953 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4044 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1495,Z5081,Z1495,Z1495⟩,⟨Z2361,(R (R Z5785 u36 36) u100 100),Z2361,Z2361⟩,⟨Z3208,Z7172,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4432 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R Z5220 u124 124),Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z6139,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3327,(R (R (R Z7518 u24 24) u88 88) u110 110),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,(R (R Z7545 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R (R Z4572 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1811,(R (R Z5270 u36 36) u100 100),Z1811,Z1811⟩,⟨Z2686,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2686,Z2686⟩⟩,⟨⟨(R u1 Z201 1),Z3647,Z7709,(R u1 Z201 1)⟩,⟨Z1052,(R (R Z4849 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2121,(R Z5462 u124 124),Z2121,Z2121⟩,⟨(R u127 Z2852 127),(R (R Z6765 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3845,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z4998 u76 76),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2241,(R Z5707 u124 124),Z2241,Z2241⟩,⟨(R u127 Z3062 127),Z7029,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4144,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1532 90),Z5134,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R Z2478 u40 40),Z5859,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3242 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3503,(R Z7567 u92 92),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4652,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),Z5320,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2732 113),(R (R Z6395 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z249,Z3716,Z7760,Z249⟩,⟨Z1085,(R Z4908 u76 76),Z1085,Z1085⟩,⟨Z2144,(R (R Z5588 u36 36) u100 100),Z2144,Z2144⟩,⟨(R u104 Z2899 104),(R (R Z6804 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,⟨(R Z1390 u92 92),(R (R (R Z5018 u36 36) u76 76) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5747,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3124,(R (R Z7093 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z686,Z4261,Z686,Z686⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5154 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z5999,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),Z7452,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,(R Z7641 u92 92),(R u1 Z100 1)⟩,⟨Z949,Z4720,Z949,Z949⟩,⟨Z1989,(R (R Z5363 u36 36) u100 100),Z1989,Z1989⟩,⟨(R Z2778 u38 38),Z6558,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z293 102),Z3758,Z7847,(R u102 Z293 102)⟩,⟨Z1129,(R Z4933 u76 76),Z1129,Z1129⟩,⟨Z2170,(R (R Z5616 u36 36) u100 100),Z2170,Z2170⟩,⟨(R u113 Z2955 113),(R Z6889 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3980,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1464,(R Z5055 u76 76),Z1464,Z1464⟩,⟨(R Z2342 u110 110),(R (R (R Z5772 u36 36) u100 100) u124 124),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3177,Z7132,Z3177,Z3177⟩⟩,⟨⟨Z714,Z4320,Z714,Z714⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5188 u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6087 u110 110),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3299 127),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z155,Z3613,(R (R Z7684 u92 92) u110 110),Z155⟩,⟨Z980,(R (R Z4758 u36 36) u100 100),Z980,Z980⟩,⟨(R u104 Z2076 104),Z5399,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2806,(R Z6697 u110 110),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1248,(R (R (R Z4956 u36 36) u76 76) u100 100),Z1248,Z1248⟩,⟨Z2203,Z5659,Z2203,Z2203⟩,⟨(R u90 Z2998 90),(R (R Z6957 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z567,(R Z4064 u76 76),Z567,Z567⟩,⟨Z1500,(R Z5086 u124 124),Z1500,Z1500⟩,⟨(R Z2370 u38 38),Z5818,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3216,(R (R Z7310 u24 24) u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z737 15),Z4456,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1736 u36 36),Z5243,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2632 113),Z6158,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3355,(R (R Z7523 u24 24) u88 88),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3445,(R (R Z7555 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R (R Z4580 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1815 u100 100),(R (R Z5274 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z6366 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3663,Z7720,(R u1 Z213 1)⟩,⟨Z1059,(R (R Z4863 u36 36) u100 100),Z1059,Z1059⟩,⟨Z2131,(R (R Z5469 u36 36) u100 100),Z2131,Z2131⟩,⟨Z2870,(R Z6781 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z415 1),Z3854,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R (R Z5002 u36 36) u76 76) u100 100),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2248,(R (R Z5712 u36 36) u100 100),Z2248,Z2248⟩,⟨Z3079,Z7071,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z645 79),Z4168,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1536,(R (R Z5138 u36 36) u100 100),Z1536,Z1536⟩,⟨(R Z2503 u110 110),Z5865,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3248 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3521,Z7583,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u90 (R u82 Z905 82) 90),(R Z4668 u124 124),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5345,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2743 113),Z6438,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3726,Z7786,(R Z270 u38 38)⟩,⟨(R (R Z1098 u18 18) u24 24),(R Z4914 u76 76),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2148,Z5597,Z2148,Z2148⟩,⟨(R u49 Z2917 49),(R (R Z6825 u92 92) u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z472,Z3880,Z472,Z472⟩,⟨Z1400,(R (R Z5034 u76 76) u124 124),Z1400,Z1400⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R Z5752 u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨(R u63 Z3128 63),Z7106,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,(R (R Z4273 u36 36) u100 100),Z691,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5168,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),Z6031,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,(R (R Z7648 u92 92) u110 110),(R u65 Z117 65)⟩,⟨Z953,(R Z4732 u124 124),Z953,Z953⟩,⟨(R u104 Z2004 104),Z5370,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2787 102),Z6590,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3762,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1153 u24 24),(R Z4937 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2177,Z5637,Z2177,Z2177⟩,⟨Z2965,Z6927,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z513 15),Z4004,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1470,Z5062,Z1470,Z1470⟩,⟨Z2347,(R (R (R Z5777 u36 36) u100 100) u124 124),Z2347,Z2347⟩,⟨Z3195,Z7158,Z3195,Z3195⟩⟩,⟨⟨(R Z721 u110 110),Z4344,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5196,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z6110,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3617,Z7688,(R Z165 u36 36)⟩,⟨Z1006,(R (R Z4774 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2095,Z5404,Z2095,Z2095⟩,⟨(R u63 Z2823 63),Z6713,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z353,Z3816,Z353,Z353⟩,⟨(R u90 Z1264 90),(R Z4965 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2214,(R (R Z5665 u36 36) u100 100),Z2214,Z2214⟩,⟨(R u90 Z3010 90),(R Z6972 u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z574,(R (R (R Z4084 u36 36) u76 76) u100 100),Z574,Z574⟩,⟨Z1508,(R Z5100 u124 124),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5827,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3225,(R (R Z7315 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z744 79),Z4484,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1757 102),Z5247,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2636 113),Z6255,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3376,(R (R Z7528 u24 24) u88 88),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3458,(R (R Z7559 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u79 Z786 79),(R (R Z4588 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1893 u38 38),Z5294,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2701 49),(R (R Z6381 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,Z7726,(R u65 Z227 65)⟩,⟨Z1069,(R (R Z4867 u36 36) u100 100),Z1069,Z1069⟩,⟨Z2136,Z5487,Z2136,Z2136⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6795 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3862,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R Z5009 u76 76),Z1356,Z1356⟩,⟨Z2255,(R (R Z5716 u36 36) u100 100),Z2255,Z2255⟩,⟨Z3089,(R (R Z7084 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z656 79),(R Z4184 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1540,Z5145,Z1540,Z1540⟩,⟨(R u49 Z2513 49),(R Z5871 u124 124),(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3252 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,Z7622,(R u65 Z68 65)⟩,⟨Z917,(R Z4688 u124 124),Z917,Z917⟩,⟨(R u102 Z1957 102),Z5352,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2753,Z6503,Z2753,Z2753⟩⟩,⟨⟨(R u102 Z277 102),Z3735,Z7807,(R u102 Z277 102)⟩,⟨(R u82 Z1108 82),(R (R Z4919 u76 76) u124 124),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2152,Z5605,Z2152,Z2152⟩,⟨(R u49 Z2930 49),(R Z6852 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3886,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1404,(R Z5041 u76 76),Z1404,Z1404⟩,⟨Z2313,(R (R Z5764 u36 36) u100 100),Z2313,Z2313⟩,⟨(R u127 Z3153 127),(R Z7115 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z695,Z4288,Z695,Z695⟩,⟨Z1606,Z5175,Z1606,Z1606⟩,⟨(R u49 Z2543 49),(R (R Z6047 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),(R (R Z7496 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3579,(R Z7666 u92 92),(R u65 Z128 65)⟩,⟨(R Z964 u81 81),(R Z4740 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2029,(R (R Z5375 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u102 Z2791 102),(R Z6615 u110 110),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3767,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1171,(R (R (R Z4942 u36 36) u76 76) u100 100),Z1171,Z1171⟩,⟨(R Z2184 u110 110),Z5647,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z2979,(R (R Z6948 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u15 Z524 15),Z4028,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1482,Z5072,Z1482,Z1482⟩,⟨Z2354,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2354,Z2354⟩,⟨Z3199,Z7164,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z727 15),Z4360,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5206 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),Z6125,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3323,(R (R Z7513 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3632,Z7695,(R (R Z189 u76 76) u100 100)⟩,⟨Z1025,(R (R Z4789 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2107,Z5412,Z2107,Z2107⟩,⟨(R u127 Z2834 127),(R Z6727 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3826,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1280,(R Z4983 u76 76),Z1280,Z1280⟩,⟨Z2223,(R (R Z5671 u36 36) u100 100),Z2223,Z2223⟩,⟨(R u63 Z3024 63),(R Z6980 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z585,(R Z4104 u76 76),Z585,Z585⟩,⟨Z1515,Z5123,Z1515,Z1515⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5834,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u110 110),(R (R Z7319 u24 24) u88 88),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z749 79),Z4504,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1786 u36 36),Z5257,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2654,(R (R Z6295 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3393,(R (R (R Z7535 u24 24) u88 88) u110 110),Z3393,Z3393⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33053 ok33053)
