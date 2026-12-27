import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s35709 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375425) (lf 7748542312855034740744) (lf 90117)) (node (lf 1564815) (lf 138546787147840) (lf 7748515317645549535288) (lf 1564815)) (node (lf 7047094281) (lf 100067638165550) (lf 7047094281) (lf 7047094281)) (node (lf 62129856946281) (lf 860288693830090772) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 3408241) (lf 7674737324360576057356) (lf 1138699)) (node (lf 1400973) (lf 1134992876326060048) (lf 8560199086184591867974) (lf 1400973)) (node (lf 7584096337) (lf 119858847760448) (lf 7584096337) (lf 7584096337)) (node (lf 16712130743) (lf 1098983323848310826) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 734172511369134104) (lf 8707800032884510294036) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 810733705034432536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956382669815962) (lf 7516815424) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050869) (lf 1098987168514957382) (lf 17249050869) (lf 17249050869))) (node (node (lf 6789122479188201341064) (lf 123156241842222) (lf 7231952430489609371686) (lf 6789122479188201341064)) (node (lf 139100906021045) (lf 8265123213309972791320) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443547845) (lf 105012487553032) (lf 16443547845) (lf 16443547845)) (node (lf 3293453) (lf 765686706262540296) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3342663) (lf 6936642381429482881036) (lf 1597575)) (node (lf 123156108116120) (lf 138551552344140) (lf 8707800052675719594040) (lf 123156108116120)) (node (lf 1053962173196812426) (lf 102258876825646) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332403) (lf 1062930883168428052) (lf 8255332403) (lf 8255332403))) (node (node (lf 1155085) (lf 3375485) (lf 801722100888141844) (lf 1155085)) (node (lf 63225878470707) (lf 119858847760400) (lf 8560235120479169036368) (lf 63225878470707)) (node (lf 12470512453668770955282) (lf 1135024765922148438) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121032761) (lf 882810542673657912) (lf 8121032761) (lf 8121032761))) (node (node (lf 86321931657349) (lf 963859940656201752) (lf 846774590507466788) (lf 86321931657349)) (node (lf 66524816023577) (lf 927825091356901400) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 981897974504865868) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 1044957723055947856) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 12080930892) (lf 8560172049193664806954) (lf 12550643867)) (node (lf 11806208975238779568160) (lf 1008892084880785436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781927) (lf 909832137216704520) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 7231889363602151653384) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 6789149493632830849036) (lf 4630683653)) (node (lf 56628540203047) (lf 119859854573658) (lf 7674737350748855124028) (lf 56628540203047)) (node (lf 44535523139655) (lf 7516815406) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250681444) (lf 115461539381284) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301739535) (lf 10939367491) (lf 7231925398996240449556) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 1116994970222805008) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 100063074844726) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 1044940129527726140) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175955) (lf 89620667170844) (lf 1062950674377408548) (lf 3691175955)) (node (lf 1116994424628740248) (lf 1116991673835913240) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 106994141370981130044981282) (lf 8265105228598277226574) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 1099005860212703327) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478020867438799962124) (lf 100066497396790) (lf 7674728338052042227762) (lf 10478020867438799962124)) (node (lf 15369543813) (lf 819740899189112860) (lf 15369543813) (lf 15369543813)) (node (lf 16846266603) (lf 1099000913752653832) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 8707664918298619166728) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 8707691942095406694412) (lf 9597689991)) (node (lf 1908873) (lf 83567178874896) (lf 8560181070686570725444) (lf 1908873)) (node (lf 5436465229) (lf 100067638247478) (lf 5436465229) (lf 5436465229)) (node (lf 139104664461493) (lf 1004410480183771174) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1543675923) (lf 10939367440) (lf 7453331363877431509012) (lf 1543675923)) (node (lf 1098981675520925874) (lf 963883575726948368) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 991319) (lf 102262098100282) (lf 991319) (lf 991319)) (node (lf 68727732019261) (lf 1044942872669356095) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1677910037) (lf 1134996726765027356) (lf 936859778536783908) (lf 1677910037)) (node (lf 7010609527555859234970) (lf 963853888912883736) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 1008926170815397978) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 9002641686692668473352) (lf 3260675) (lf 3260675))) (node (node (lf 221199) (lf 1008908582051905594) (lf 8560235103986494619698) (lf 221199)) (node (lf 7047012421) (lf 1008892084881031196) (lf 7047012421) (lf 7047012421)) (node (lf 13429788193594314408012) (lf 909804096918732812) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3408183) (lf 8560136001704948105224) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 7748569334452799012872) (lf 155659)) (node (lf 2214830097) (lf 117658683621452) (lf 7674737348549831868472) (lf 2214830097)) (node (lf 50033081278475) (lf 117659824472110) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242088) (lf 1004410478975811604) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 2885902347) (lf 3539313) (lf 7674755338759085572108) (lf 2885902347)) (node (lf 1941693) (lf 5100650512) (lf 8707800060372300988486) (lf 1941693)) (node (lf 15034097870) (lf 138550545711168) (lf 15034097870) (lf 15034097870)) (node (lf 16577781943) (lf 846774592856358962) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496389) (lf 107214464548888) (lf 9003056024455457079316) (lf 15944596496389)) (node (lf 135802102669491) (lf 702645109854011416) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794205) (lf 1117005965339246656) (lf 1794205) (lf 1794205)) (node (lf 16980549869) (lf 945866978798223434) (lf 16980549869) (lf 16980549869))) (node (node (lf 828750302635278472) (lf 7516741678) (lf 8707745999584586399782) (lf 828750302635278472)) (node (lf 16980091061) (lf 9150593950447406153752) (lf 16980091061) (lf 16980091061)) (node (lf 7986815079) (lf 860280996443275272) (lf 7986815079) (lf 7986815079)) (node (lf 3457297) (lf 882780298319003656) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335443) (lf 3260747) (lf 8559955859918876213260) (lf 1335443)) (node (lf 352291) (lf 113262784806990) (lf 9002956965054864048184) (lf 352291)) (node (lf 44535388921869) (lf 1116994970222805038) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443662547) (lf 105015306240036) (lf 16443662547) (lf 16443662547))) (node (node (lf 42333143965709) (lf 3506557) (lf 891794094777729044) (lf 42333143965709)) (node (lf 11289920813158002606098) (lf 138550545711120) (lf 9003074071839315427408) (lf 11289920813158002606098)) (node (lf 8929206034056095482002) (lf 123157382824032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456441) (lf 945860937456959544) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876933) (lf 1008913529116033048) (lf 936846584397053988) (lf 10268876933)) (node (lf 1405189058262908952) (lf 83570400280600) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 12987084341976450596896) (lf 1008923970718318668) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2105535) (lf 1099000918584492112) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 119859855130714) (lf 8560235099588448108586) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 819754098697355292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121098345) (lf 1004417075240370184) (lf 8121098345) (lf 8121098345)) (node (lf 3473695) (lf 7748398197666958622728) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 8707610877302113878028) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 123158389456992) (lf 7748542341442337062972) (lf 10847144912192639614982)) (node (lf 131405666967755) (lf 117655261069358) (lf 131405666967755) (lf 131405666967755)) (node (lf 1675407239156768868) (lf 127558314950692) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 5301723143) (lf 89620666875920) (lf 8560090972305744085012) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 117653516058640) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5839052823) (lf 100063074943030) (lf 5839052823) (lf 5839052823)) (node (lf 16980599027) (lf 891820491177246788) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893319) (lf 89620667269148) (lf 936852081955274788) (lf 10268893319)) (node (lf 67624059232307) (lf 819738700165857304) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876163) (lf 9150593980134220103758) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 5460866824533992112136) (lf 8658034753) (lf 8658034753))) (node (node (lf 88521223348365) (lf 1008913531129298998) (lf 9002893911361545863218) (lf 88521223348365)) (node (lf 6912925767) (lf 8264979100320919928860) (lf 6912925767) (lf 6912925767)) (node (lf 16040943787) (lf 76972189581324) (lf 16040943787) (lf 16040943787)) (node (lf 3309867) (lf 7305739390291907379208) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 7453331359479384997900) (lf 11208351879)) (node (lf 32438747488267) (lf 981868287690473488) (lf 7748542345840383574084) (lf 32438747488267)) (node (lf 6510223439) (lf 100067638640694) (lf 6510223439) (lf 6510223439)) (node (lf 2023543) (lf 945847187588923430) (lf 2023543) (lf 2023543))) (node (node (lf 3422740499) (lf 117660831105040) (lf 7305793440084505690132) (lf 3422740499)) (node (lf 1098981675520925844) (lf 981902372551442448) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 794649) (lf 102262098198586) (lf 794649) (lf 794649)) (node (lf 68727329366077) (lf 1062957277017636932) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677893641) (lf 107214597963822) (lf 1044949469739221028) (lf 1677893641)) (node (lf 9224227823600260169882) (lf 1134990677303099416) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 1117015860944175200) (lf 7047258149) (lf 7047258149)) (node (lf 3326211) (lf 6567707497755597504520) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 1116999922454822970) (lf 9003056040948131495986) (lf 86441664369572614215221262)) (node (lf 5436399625) (lf 927827292662120476) (lf 5436399625) (lf 5436399625)) (node (lf 16980484325) (lf 1044940126306500620) (lf 16980484325) (lf 16980484325)) (node (lf 3178809) (lf 7453367386077380771848) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 8560235080896750436360) (lf 1106053)) (node (lf 4362346521) (lf 123158389325900) (lf 9002902921859335503928) (lf 4362346521)) (node (lf 99740291233316286277107722) (lf 136351522422830) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132188991568) (lf 909808494965243924) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11476770955) (lf 3309941) (lf 7748569336651822268428) (lf 11476770955)) (node (lf 25841409253391) (lf 7516569616) (lf 9003056051943247773766) (lf 25841409253391)) (node (lf 15034097870) (lf 123157382692940) (lf 15034097870) (lf 15034097870)) (node (lf 8121147509) (lf 891817741525762098) (lf 8121147509) (lf 8121147509))) (node (node (lf 1243008891726479364) (lf 89620398735384) (lf 891803990382395428) (lf 1243008891726479364)) (node (lf 9076653869361651925158) (lf 702645112269930520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980385949) (lf 1135024762163740736) (lf 16980385949) (lf 16980385949)) (node (lf 9445872513900345131196) (lf 1062960575552520266) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1946378251) (lf 138551552344110) (lf 6936804527508742930474) (lf 1946378251)) (node (lf 532543) (lf 9298275989428408090648) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 860290892048072712) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 1044909887320260616) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3457357) (lf 846753699786424332) (lf 872488965)) (node (lf 1466531) (lf 1008923975214694486) (lf 7305793462074738245692) (lf 1466531)) (node (lf 59928820162629) (lf 123151745286190) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846315731) (lf 107758515421220) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887797112474035109892) (lf 3408255) (lf 1062930883167944724) (lf 9887797112474035109892)) (node (lf 100617462112403) (lf 1008906378532012048) (lf 9003074085033454960744) (lf 100617462112403)) (node (lf 16443400389) (lf 138550545711216) (lf 16443400389) (lf 16443400389)) (node (lf 141303956185273) (lf 1062954527768805432) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12147990677) (lf 1116999920173121560) (lf 1098976173398310948) (lf 12147990677)) (node (lf 136901614297269) (lf 837768496938434584) (lf 136901614297269) (lf 136901614297269)) (node (lf 1153045214564843680) (lf 119854284357708) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023663) (lf 1062964968028889170) (lf 2023663) (lf 2023663))) (node (node (lf 15944730714125) (lf 12080513091) (lf 7305739413381651562546) (lf 15944730714125)) (node (lf 614467) (lf 963869286773473308) (lf 614467) (lf 614467)) (node (lf 136355080093924) (lf 1044940126038065160) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195173) (lf 6789203534629336137736) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882786900221427845) (lf 3359067) (lf 7305712370893166362636) (lf 882786900221427845)) (node (lf 1515687) (lf 136352529055856) (lf 8560226102284798001212) (lf 1515687)) (node (lf 131405532717255) (lf 1135026961187029038) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664576181) (lf 134148203995172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 44531361882121) (lf 12080930832) (lf 7305739396888977145876) (lf 44531361882121)) (node (lf 103915996995733) (lf 138546787123216) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108007568553951430) (lf 1008906379606097974) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 909834883244310596) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 936856480001851428) (lf 14429642899)) (node (lf 67623924949035) (lf 9150404799263056248856) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 981902374027870294) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 6936606350433440595976) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537312397) (lf 1135014320695902262) (lf 9002902918560800620594) (lf 10537312397)) (node (lf 118211393151111) (lf 963856087936139292) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 860285394758287372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506479) (lf 8560117987306438590472) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 7305793435686459179020) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 1134990677302771728) (lf 8560226106682844512324) (lf 10994736874783047434250)) (node (lf 53331750412305) (lf 102266661601338) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986896983) (lf 1098969576328912934) (lf 7986896983) (lf 7986896983))) (node (node (lf 82814444134824463330082835) (lf 123158389325840) (lf 8560172037099036901396) (lf 82814444134824463330082835)) (node (lf 65424767508531) (lf 119854284357648) (lf 65424767508531) (lf 65424767508531)) (node (lf 1794139) (lf 9298122885732774887482) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227553852) (lf 1004417079401119814) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 84626873552489231146975240) (lf 4496818222) (lf 1062977062656868388) (lf 84626873552489231146975240)) (node (lf 68723570860061) (lf 1008889885857775640) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 107764958093380) (lf 7852564549) (lf 7852564549)) (node (lf 3408135) (lf 7305577260705321746440) (lf 3408135) (lf 3408135))) (node (node (lf 1564833) (lf 117660831105088) (lf 7453331383668640809016) (lf 1564833)) (node (lf 663621) (lf 963856089681149980) (lf 663621) (lf 663621)) (node (lf 7584211047) (lf 1062926485121916940) (lf 7584211047) (lf 7584211047)) (node (lf 3391803) (lf 9002893888271801679880) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 9003056017858387312648) (lf 1597573)) (node (lf 6510092321) (lf 136350381572172) (lf 8707773031077955321912) (lf 6510092321)) (node (lf 129206509461643) (lf 1008906378532012078) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679251) (lf 1044940126843371540) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476885643) (lf 3449251) (lf 8560235083095773691916) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 102266661453840) (lf 8560235117180634153034) (lf 11142328850567594852366)) (node (lf 63227757748243) (lf 963883582035247182) (lf 63227757748243) (lf 63227757748243)) (node (lf 70926621122617) (lf 1098983324385181746) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10268876947) (lf 89620398833688) (lf 882798990016725028) (lf 10268876947)) (node (lf 1515577) (lf 819738698689396760) (lf 1515577) (lf 1515577)) (node (lf 778331) (lf 136347495825472) (lf 778331) (lf 778331)) (node (lf 1007679) (lf 945870277333106768) (lf 1007679) (lf 1007679))) (node (node (lf 3959644171) (lf 102266661527610) (lf 7231970447087142141994) (lf 3959644171)) (node (lf 1564859) (lf 85766202310684) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 1004410478170505224) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 8560036922513145774088) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 936825693676011532) (lf 1409392645)) (node (lf 1315106069256880132) (lf 1117010366271782998) (lf 8560172059089269456956) (lf 1315106069256880132)) (node (lf 12249124497688531386436) (lf 113254932774958) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2007157) (lf 111063492804644) (lf 2007157) (lf 2007157))) (node (node (lf 85771370446980) (lf 3539327) (lf 8560036929110215540756) (lf 85771370446980)) (node (lf 102816619585683) (lf 102258876825616) (lf 102816619585683) (lf 102816619585683)) (node (lf 1613973) (lf 9150422830154240180278) (lf 1613973) (lf 1613973)) (node (lf 1121531563521933496) (lf 891816086688284732) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1677910035) (lf 107214464581660) (lf 909828284765110308) (lf 1677910035)) (node (lf 12416622745) (lf 963869286505037848) (lf 12416622745) (lf 12416622745)) (node (lf 876647) (lf 1117015860944044108) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 1062977068226936936) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 33537319477261) (lf 138550546030716) (lf 8560136024794692288562) (lf 33537319477261)) (node (lf 1663171) (lf 1116991674104348700) (lf 1663171) (lf 1663171)) (node (lf 7449960491) (lf 1062924286098661384) (lf 7449960491) (lf 7449960491)) (node (lf 3326245) (lf 7453286321284087955464) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 7453313345080875483148) (lf 2617368583)) (node (lf 15637880999) (lf 83565970915344) (lf 8707908141265799938108) (lf 15637880999)) (node (lf 8781650092566125297806) (lf 136347495825454) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16712114405) (lf 860290894061338662) (lf 16712114405) (lf 16712114405))) (node (node (lf 10035389081661512728588) (lf 107214597963792) (lf 8560117993903508357140) (lf 10035389081661512728588)) (node (lf 134702859493557) (lf 123151745384464) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798001593970114710) (lf 9298276005921082507318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298289549712696230074) (lf 1004417079266902084) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7896026202252887867526) (lf 89620667564060) (lf 1098986069003108388) (lf 7896026202252887867526)) (node (lf 103916399648923) (lf 837753101091291160) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 9150593984532266614870) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 7674476113383164837896) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 107214866579514) (lf 9002920932959310135346) (lf 270363)) (node (lf 1035941177349128326) (lf 1134992876326354972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930661) (lf 882782499154460684) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227955) (lf 7305757404690416893960) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9739988966106397196292) (lf 3260781) (lf 8560172032700990390284) (lf 9739988966106397196292)) (node (lf 15772115115) (lf 85766202163216) (lf 8707809066472044118084) (lf 15772115115)) (node (lf 5436448785) (lf 1116994974249844794) (lf 5436448785) (lf 5436448785)) (node (lf 7986667575) (lf 909820589593149482) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 136350381572112) (lf 9002902902068126203924) (lf 12013723795)) (node (lf 30239992635415) (lf 136347495825424) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569931) (lf 113254932774976) (lf 14698569931) (lf 14698569931)) (node (lf 16980599021) (lf 1044943972181205062) (lf 16980599021) (lf 16980599021))) (node (node (lf 88520954912905) (lf 113262784528430) (lf 6936777503711955402790) (lf 88520954912905)) (node (lf 1423205656064114716) (lf 927825093638864920) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16443580645) (lf 666607515869544456) (lf 16443580645) (lf 16443580645)) (node (lf 3211529) (lf 8559955857719852957704) (lf 3211529) (lf 3211529))) (node (node (lf 1564827) (lf 13087146048) (lf 9002857885863061717048) (lf 1564827)) (node (lf 565257) (lf 9298167905236374257692) (lf 565257) (lf 565257)) (node (lf 7449731119) (lf 81370236092436) (lf 7449731119) (lf 7449731119)) (node (lf 3178813) (lf 8560181037701221892104) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 8560199052099731406856) (lf 155653)) (node (lf 8191210140627507527822) (lf 138551552344128) (lf 8560172056890246201400) (lf 8191210140627507527822)) (node (lf 860169) (lf 102266661453870) (lf 860169) (lf 860169)) (node (lf 70926084186217) (lf 860290892853379092) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1812045835) (lf 3457393) (lf 7748524300655548481548) (lf 1812045835)) (node (lf 1941675) (lf 12079972368) (lf 8707773038774536716358) (lf 1941675)) (node (lf 6510223377) (lf 123157382692928) (lf 6510223377) (lf 6510223377)) (node (lf 16577880279) (lf 1098971775352168490) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 878287699444989976) (lf 9002947938064399990804) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 6715317487938654404632) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843419) (lf 136347495530560) (lf 1843419) (lf 1843419)) (node (lf 17249050861) (lf 1099000917913403462) (lf 17249050861) (lf 17249050861))) (node (node (lf 720660063086346376) (lf 123158389325870) (lf 7231970444888118886438) (lf 720660063086346376)) (node (lf 12685107357) (lf 981868289167409176) (lf 12685107357) (lf 12685107357)) (node (lf 1099008067021611204) (lf 74773166325768) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326221) (lf 801715503818375176) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3162443) (lf 7231790286609372577804) (lf 1204363)) (node (lf 1335331) (lf 963883583041880142) (lf 9002947957855609290808) (lf 1335331)) (node (lf 8634058124478159274122) (lf 102259682132014) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 1098983322371915796) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944059559947) (lf 3391869) (lf 828743699055018004) (lf 15944059559947)) (node (lf 63225878437907) (lf 123157382692880) (lf 8707809073069113884752) (lf 63225878437907)) (node (lf 14698602707) (lf 1008926175378800730) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950943288) (lf 882806688410271800) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516339658901) (lf 963877532842246168) (lf 882803388063301668) (lf 99516339658901)) (node (lf 1405158271937331224) (lf 963853888912736280) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827031) (lf 113257214492748) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 1062963868517261392) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 13087703116) (lf 8560181056392919564330) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 85769423536156) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 909801897895477256) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 7305676339897124077576) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 6936723446222775697420) (lf 4630814725)) (node (lf 56628003266567) (lf 1117012567442522202) (lf 7748524327043827548220) (lf 56628003266567)) (node (lf 100949364644900102929465358) (lf 136347495530542) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1675407239156768882) (lf 115455096930340) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 3154239499) (lf 10939662403) (lf 7305712375291212873748) (lf 3154239499)) (node (lf 8929061901273753084066) (lf 1135009369000722448) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5839151175) (lf 1116992771199598646) (lf 5839151175) (lf 5839151175)) (node (lf 8389615675) (lf 1044938474623066172) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838659591) (lf 85766403784732) (lf 1098979471933243428) (lf 5838659591)) (node (lf 1531963) (lf 1135006072345427992) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 963883577471844430) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 1099005867393450088) (lf 8658067521) (lf 8658067521))) (node (node (lf 86322065875085) (lf 107214598045750) (lf 7748515314347014651954) (lf 86322065875085)) (node (lf 125357547602052) (lf 9150404801462079504412) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906726091) (lf 860268902083624972) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 9002812823478508863496) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 9002839847275296391180) (lf 10134560903)) (node (lf 15637880969) (lf 83567984181264) (lf 8707755023276515573828) (lf 15637880969)) (node (lf 53331750412365) (lf 100067638345782) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980549813) (lf 891817740720455718) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812111379) (lf 13086851088) (lf 7674692292762348781588) (lf 1812111379)) (node (lf 9002857885867424759956) (lf 1008919572671741968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 712729) (lf 1116994970222854202) (lf 712729) (lf 712729)) (node (lf 70926889558125) (lf 1044942878508122180) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31337759301641) (lf 1135014318951071772) (lf 1044946171204288548) (lf 31337759301641)) (node (lf 9224227824150620029098) (lf 1008889885857677336) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 9150593986731289870426) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 666607514057605128) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 1008913531397734458) (lf 8707809056576439468082) (lf 778267)) (node (lf 4765294601) (lf 85769423781916) (lf 4765294601) (lf 4765294601)) (node (lf 13429788191944845590604) (lf 936825694683004940) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3424567) (lf 8707709954294892953608) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3522881) (lf 8560226073697495678984) (lf 286739)) (node (lf 4362346525) (lf 117660831105100) (lf 7748524324844804292664) (lf 4362346525)) (node (lf 99740291233317385855918146) (lf 119858847760430) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577312605488510992464) (lf 891817739512496148) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5033517067) (lf 3178869) (lf 7748542315054057996300) (lf 5033517067)) (node (lf 1941645) (lf 117653515911184) (lf 9002947965552190685254) (lf 1941645)) (node (lf 15034097870) (lf 113261777895500) (lf 15034097870) (lf 15034097870)) (node (lf 16577650871) (lf 882810542271004722) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182728842672787832836) (lf 878301993096364056) (lf 9003074038853966594068) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 7895909108658213191704) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980336797) (lf 1008923970718318656) (lf 16980336797) (lf 16980336797)) (node (lf 139104664527037) (lf 1044946177043005514) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 828750302635262088) (lf 136350381572142) (lf 8707800042780114944038) (lf 828750302635262088)) (node (lf 16980091037) (lf 9298167903037351002136) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 860285394489851912) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 891787497707962376) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597587) (lf 3293515) (lf 9002677717688710758412) (lf 1597587)) (node (lf 417827) (lf 1117005970372755534) (lf 8707908139066776682552) (lf 417827)) (node (lf 59928551710789) (lf 1135009369000722478) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662515) (lf 105015708942372) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887580933094851559428) (lf 3539325) (lf 909808493555646484) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 100059853537296) (lf 8707908153360427843666) (lf 11289920815357025861650)) (node (lf 1728709) (lf 1117015864970772576) (lf 1728709) (lf 1728709)) (node (lf 141303956283625) (lf 945857083193573432) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12147957909) (lf 89620399128600) (lf 945853783786012708) (lf 12147957909)) (node (lf 1405189058732695576) (lf 1116976278525034520) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 17248821457) (lf 117655261069388) (lf 17248821457) (lf 17248821457)) (node (lf 2056439) (lf 1044950575089516626) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 123157382692899) (lf 8707908131370195288106) (lf 14698373275)) (node (lf 1597507) (lf 837768497206870044) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 945860934235734024) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490079) (lf 8560054936911655288840) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 6789203536828359393292) (lf 10000375941)) (node (lf 12282290311) (lf 1117015863829921888) (lf 8560199080687033729084) (lf 12282290311)) (node (lf 114912858300559) (lf 1117010363385823278) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712114419) (lf 129755190755364) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301985295) (lf 107212852920336) (lf 9002812830075578630164) (lf 5301985295)) (node (lf 103916265447603) (lf 123151745286160) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116164807) (lf 1116992771199696950) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 891820484734795844) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282175639) (lf 85767007789084) (lf 1044938474622779428) (lf 12282175639)) (node (lf 33539064422427) (lf 7896026202248525037592) (lf 33539064422427) (lf 33539064422427)) (node (lf 1876131) (lf 1117005965339525198) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 630578717038575624) (lf 8657969249) (lf 8657969249))) (node (node (lf 10805813397) (lf 100066497790006) (lf 7453376416366379712562) (lf 10805813397)) (node (lf 56630687883271) (lf 837755300114546716) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250187) (lf 860278797688422412) (lf 16846250187) (lf 16846250187)) (node (lf 3326251) (lf 7453313342881852227592) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 7748479264659274694668) (lf 13355835527)) (node (lf 58827831894059) (lf 1008889885857349648) (lf 8560199085085080240196) (lf 58827831894059)) (node (lf 7583965263) (lf 1116992775226589238) (lf 7583965263) (lf 7583965263)) (node (lf 8121147495) (lf 1044940128051331110) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422773267) (lf 119857706909712) (lf 7453367392674450538516) (lf 3422773267)) (node (lf 1499191) (lf 1008923970718318608) (lf 1499191) (lf 1499191)) (node (lf 8120967193) (lf 1116994970222952506) (lf 8120967193) (lf 8120967193)) (node (lf 14020102025499227619436) (lf 1062957271447494724) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3825410069) (lf 102265520603182) (lf 1062963868517138468) (lf 3825410069)) (node (lf 1548349) (lf 927825091357147160) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 9298276029010826690656) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 6789068426640514777096) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 10939367488) (lf 9003074055346641010738) (lf 1319067)) (node (lf 860231) (lf 9150512887853136592924) (lf 860231) (lf 860231)) (node (lf 138554371817700) (lf 1044912086343999500) (lf 138554371817700) (lf 138554371817700)) (node (lf 3211577) (lf 7674728314962298044424) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138821) (lf 3260741) (lf 8707809033486695284744) (lf 1138821)) (node (lf 6509830169) (lf 10939662412) (lf 7674755362948341383224) (lf 6509830169)) (node (lf 99740291233317385788735498) (lf 138550545711150) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 936830092729516052) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 3342709) (lf 8560226075896518934540) (lf 13624254603)) (node (lf 61026049810471) (lf 136347495284752) (lf 8560226109981379395658) (lf 61026049810471)) (node (lf 1835217) (lf 12080513100) (lf 1835217) (lf 1835217)) (node (lf 66528440393785) (lf 936853737799548978) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1243008891927830532) (lf 83567380529176) (lf 936839987327189028) (lf 1243008891927830532)) (node (lf 9076653869361651925142) (lf 9150287705672744402968) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2072733) (lf 123152819290176) (lf 2072733) (lf 2072733)) (node (lf 1056879) (lf 1062960569982378058) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 100067639058486) (lf 7231952432688632627242) (lf 3959660571)) (node (lf 516155) (lf 98966515859484) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 846751503112175624) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 1062924286098178056) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 882782497342259212) (lf 1409359877)) (node (lf 160531180961796) (lf 1008923977362178134) (lf 7453367414664683094076) (lf 160531180961796)) (node (lf 44535388872717) (lf 7516717102) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846315699) (lf 122608700391460) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797112474236461060) (lf 3441023) (lf 1098959680723779604) (lf 9887797112474236461060)) (node (lf 133602945179827) (lf 100063074762768) (lf 133602945179827) (lf 133602945179827)) (node (lf 14161584277) (lf 1135043457619820664) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315284712) (lf 1098983324787834936) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12147925125) (lf 1135014318682636312) (lf 846777889042399268) (lf 12147925125)) (node (lf 12416639129) (lf 98966247571480) (lf 12416639129) (lf 12416639129)) (node (lf 876645) (lf 1117012562409111628) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 1098993770618060882) (lf 2023647) (lf 2023647))) (node (node (lf 33537051025429) (lf 136351522422819) (lf 7231970451485188653106) (lf 33537051025429)) (node (lf 680003) (lf 981883685282988060) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1044909887320743944) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 6936777487219280986120) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3391835) (lf 9002812825677532119052) (lf 1105927)) (node (lf 1368201) (lf 138549404860528) (lf 8707800054874742849596) (lf 1368201)) (node (lf 113813078204559) (lf 123152819290158) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662517) (lf 860280998456541222) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035172900632860393480) (lf 12080144400) (lf 7453313349478921994260) (lf 10035172900632860393480)) (node (lf 134702859460787) (lf 113254932774928) (lf 134702859460787) (lf 134702859460787)) (node (lf 999917328870719638) (lf 9150593966940080570422) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 1004413780731969604) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 981891931620196380) (lf 945863679390810148) (lf 12282159239)) (node (lf 94905178124558541550665754) (lf 9297978751853001097240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 9150566962934502342742) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 7231754255613330292744) (lf 17249050849) (lf 17249050849))) (node (node (lf 12684861589) (lf 102265520652346) (lf 7674755359649806499890) (lf 12684861589)) (node (lf 127007486173319) (lf 1008892084880932892) (lf 127007486173319) (lf 127007486173319)) (node (lf 1941613) (lf 860288693293219852) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 8707691939896383438856) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 7453367388276404027404) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 85764994203664) (lf 8707800059272789360708) (lf 10994736881380117200906)) (node (lf 62127843434513) (lf 963872586918969402) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986896951) (lf 882810541734133802) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659219) (lf 10939662352) (lf 9002893894868871446548) (lf 10134659219)) (node (lf 31339772698647) (lf 123152819290128) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765570287405265141786) (lf 9298167921729048674362) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 14020088513050675347516) (lf 945864779774967878) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84122774184073) (lf 13086752814) (lf 1099005860212703268) (lf 84122774184073)) (node (lf 68723839311901) (lf 83570400526360) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 134153237332063) (lf 7852564517) (lf 7852564517)) (node (lf 3424519) (lf 7453151213295266594824) (lf 3424519) (lf 3424519))) (node (node (lf 1826977) (lf 123156241842240) (lf 7674692312553558081592) (lf 1826977)) (node (lf 7047094341) (lf 9150548916650155622428) (lf 7047094341) (lf 7047094341)) (node (lf 7584211023) (lf 1098983321835044876) (lf 7584211023) (lf 7584211023)) (node (lf 3473723) (lf 7453376393276635529224) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 9003074032256896827400) (lf 1138823)) (node (lf 10805813401) (lf 136347495530563) (lf 9002920936257845018680) (lf 10805813401)) (node (lf 1053962173398212802) (lf 100063074762798) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7852679219) (lf 1044916484390510612) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 3539321) (lf 8707809035685718540300) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 12080119824) (lf 8707809069770579001418) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 1008919578309034062) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8121131113) (lf 860290895269298232) (lf 8121131113) (lf 8121131113))) (node (node (lf 99516339626131) (lf 83567984533528) (lf 891806189405683748) (lf 99516339626131)) (node (lf 35737953558553) (lf 837753097467314200) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 138546787516480) (lf 778327) (lf 778327)) (node (lf 974959) (lf 1004418179583852624) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 107214867431482) (lf 7305793452179133595690) (lf 6107389979)) (node (lf 1564855) (lf 85767007617052) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 891817738707189768) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 9002758780282980319240) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 1044912086343516172) (lf 2483134469)) (node (lf 1315106069256880132) (lf 1117010368419266646) (lf 8707746011679214305340) (lf 1315106069256880132)) (node (lf 12248998395249496195084) (lf 117653516156974) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 68727597867123) (lf 111057050353700) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171471) (lf 10939293712) (lf 6789167512429386874900) (lf 1171471)) (node (lf 133603213631667) (lf 102259682131984) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007189) (lf 9297996782744185028662) (lf 2007189) (lf 2007189)) (node (lf 1153058410315186360) (lf 909830485197799484) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1677910023) (lf 819744752848519196) (lf 936849882931986468) (lf 1677910023)) (node (lf 16711622837) (lf 981883685014552600) (lf 16711622837) (lf 16711622837)) (node (lf 942183) (lf 136347495825484) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 1062977062656868447) (lf 2105473) (lf 2105473))) (node (node (lf 33537050976269) (lf 138550545711171) (lf 8707709977384637136946) (lf 33537050976269)) (node (lf 1728707) (lf 1135006072613863452) (lf 1728707) (lf 1728707)) (node (lf 8255266859) (lf 1098953083654234120) (lf 8255266859) (lf 8255266859)) (node (lf 3162407) (lf 7674647250169005228040) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 7674674273965792755724) (lf 2617434119)) (node (lf 15637733513) (lf 98966247243792) (lf 9003056046445689634876) (lf 15637733513)) (node (lf 8781650092566125265038) (lf 138546787516462) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136905641205941) (lf 846767995786592294) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10035389081661512728584) (lf 102265520603152) (lf 8707691946493453205524) (lf 10035389081661512728584)) (node (lf 134702591025301) (lf 7516815376) (lf 134702591025301) (lf 134702591025301)) (node (lf 794711) (lf 102259682181178) (lf 794711) (lf 794711)) (node (lf 2072701) (lf 945863686705791044) (lf 2072701) (lf 2072701))) (node (node (lf 1253401) (lf 107212853608476) (lf 909835981346619428) (lf 1253401)) (node (lf 138001394393267) (lf 9150422813661565763608) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990851) (lf 9298167937122211463254) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 7748263089678137262088) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 963872585778118714) (lf 7748569357542543196210) (lf 270351)) (node (lf 1035945575395639430) (lf 927827290380402716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930637) (lf 1004410478438940684) (lf 68727060930637) (lf 68727060930637)) (node (lf 3277107) (lf 7453331357280361742344) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10268778631) (lf 3342701) (lf 8707745985290935238668) (lf 10268778631)) (node (lf 15771984011) (lf 85767007469584) (lf 8707908145663846449220) (lf 15771984011)) (node (lf 62128917192781) (lf 1135009372759359546) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130803) (lf 936842187357421610) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 136352529055760) (lf 8560199058696801173524) (lf 14161207443)) (node (lf 65424633258023) (lf 138546787516432) (lf 65424633258023) (lf 65424633258023)) (node (lf 14698569883) (lf 117653516156992) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180221) (lf 1044957722384859206) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 101715631349909) (lf 117660831105070) (lf 7231925408891845099558) (lf 101715631349909)) (node (lf 1423205656265465884) (lf 8265105198911463276568) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 15638241477) (lf 860268901815189512) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 8707529810309797806088) (lf 3293449) (lf 3293449))) (node (node (lf 1237135) (lf 136350381572160) (lf 7305793459875714990136) (lf 1237135)) (node (lf 7046995977) (lf 1116978477548830748) (lf 7046995977) (lf 7046995977)) (node (lf 16040943823) (lf 860278798225293332) (lf 16040943823) (lf 16040943823)) (node (lf 3244349) (lf 8707754990291166740488) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 90119) (lf 3440961) (lf 8707773004689676255240) (lf 90119)) (node (lf 1318945) (lf 113262784528460) (lf 8707746009480191049784) (lf 1318945)) (node (lf 1663051) (lf 12080119854) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 882810540257738772) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2885787659) (lf 3482023) (lf 8560181039900245147660) (lf 2885787659)) (node (lf 15906349227) (lf 102258474074128) (lf 7748569368537659473990) (lf 15906349227)) (node (lf 7583965201) (lf 12080513088) (lf 7583965201) (lf 7583965201)) (node (lf 16577880247) (lf 860288695843356722) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 89620398587928) (lf 8560235087493820203028) (lf 1220629)) (node (lf 101717107957927) (lf 6862891440528599253016) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980386011) (lf 138546787221568) (lf 16980386011) (lf 16980386011)) (node (lf 141304224653501) (lf 936859779543466058) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 828750302635278484) (lf 7516569635) (lf 7453367402570055188518) (lf 828750302635278484)) (node (lf 16980091067) (lf 9150566928849641881624) (lf 16980091067) (lf 16980091067)) (node (lf 1892455) (lf 122604673597448) (lf 1892455) (lf 1892455)) (node (lf 3375377) (lf 828737101985251336) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1335435) (lf 3195211) (lf 7305577262904345001996) (lf 1335435)) (node (lf 303139) (lf 981897981551394894) (lf 8560235107285029503032) (lf 303139)) (node (lf 44535388921925) (lf 1008908577555300398) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577896691) (lf 105014500835364) (lf 16577896691) (lf 16577896691))) (node (node (lf 42333143932939) (lf 3416479) (lf 846758097832935444) (lf 42333143932939)) (node (lf 11289668611578869858322) (lf 12080513040) (lf 8707908152260916215888) (lf 11289668611578869858322)) (node (lf 16309215443) (lf 119858847940698) (lf 16309215443) (lf 16309215443)) (node (lf 136905775554793) (lf 1004410481391730744) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537345173) (lf 981891931351760920) (lf 891810587452260388) (lf 10537345173)) (node (lf 1405189058732695606) (lf 981868287690653720) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827023) (lf 1117005965339246668) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 1098992671106433104) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 117659825102934) (lf 8560199070791429079082) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 1116978477548290076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 936853734980976648) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408159) (lf 7453250292487068925960) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 7231871351402665394188) (lf 9463472261)) (node (lf 56628540137479) (lf 1135026965952036954) (lf 8560181066288524214332) (lf 56628540137479)) (node (lf 100949364644900102929432590) (lf 138546787221550) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1675405039932162148) (lf 127556167467044) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5301723147) (lf 89620398407696) (lf 7453286327881157722132) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 5100797968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7986667603) (lf 1135007169977516086) (lf 7986667603) (lf 7986667603)) (node (lf 8255332411) (lf 1098983325056270396) (lf 8255332411) (lf 8255332411))) (node (node (lf 5838921751) (lf 107212853215260) (lf 882808885621522468) (lf 5838921751)) (node (lf 33539064487979) (lf 6863008534118911098904) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 9150548944137946316878) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 1099008059235991647) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361557) (lf 100066497495094) (lf 8560172053591711318066) (lf 10537361557)) (node (lf 1630279) (lf 837755296893321244) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 666609717040283660) (lf 15906726059) (lf 15906726059)) (node (lf 3244331) (lf 6936804508817045258248) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 7231970430594467725324) (lf 11208302727)) (node (lf 127555698213000) (lf 927825091356721168) (lf 9002902928456405270596) (lf 127555698213000)) (node (lf 62127843434573) (lf 981884786405228598) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443547829) (lf 909832139229970470) (lf 16443547829) (lf 16443547829))) (node (node (lf 3422724115) (lf 113262784528400) (lf 8560136008302017871892) (lf 3422724115)) (node (lf 1098979476296319124) (lf 113257214492688) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120885273) (lf 1135009369000771642) (lf 8120885273) (lf 8120885273)) (node (lf 70926889558077) (lf 1044942872669577284) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 31338296188949) (lf 12080930862) (lf 1062960569982205988) (lf 31338296188949)) (node (lf 9224227824150620029082) (lf 83570400428056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 1117012562409291866) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 6124985639985762959368) (lf 3293443) (lf 3293443))) (node (node (lf 778263) (lf 102265521045562) (lf 9002956961756329164850) (lf 778263)) (node (lf 663623) (lf 1116978477548535836) (lf 663623) (lf 663623)) (node (lf 13429788193594314358860) (lf 945860934504169484) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3473719) (lf 9002857859474782650376) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548883) (lf 3547567) (lf 8707800026287440527368) (lf 548883)) (node (lf 6509830173) (lf 119859854393420) (lf 8560181064089500958776) (lf 6509830173)) (node (lf 99739700883462732043010058) (lf 123157382692910) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323242064) (lf 891794096455729172) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9597722763) (lf 3228021) (lf 8560199054298754662412) (lf 9597722763)) (node (lf 15906349197) (lf 119852807602192) (lf 8560235114981610897478) (lf 15906349197)) (node (lf 1712334) (lf 117659824472140) (lf 1712334) (lf 1712334)) (node (lf 9150697582724241866934) (lf 882803389875388466) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1243008891927830546) (lf 878304192119652376) (lf 828753594659684388) (lf 1243008891927830546)) (node (lf 135801968418983) (lf 8043483061248158040088) (lf 135801968418983) (lf 135801968418983)) (node (lf 2072801) (lf 117655261069376) (lf 2072801) (lf 2072801)) (node (lf 16980549821) (lf 1044946171204460618) (lf 16980549821) (lf 16980549821))) (node (node (lf 1269787) (lf 136352529055790) (lf 7231925411090868355114) (lf 1269787)) (node (lf 1135011022429913244) (lf 1116976278525575192) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7047274535) (lf 860288693024784392) (lf 7047274535) (lf 7047274535)) (node (lf 3522833) (lf 909801896485879816) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 801717702841630732) (lf 7158066364012550996100)) (node (lf 1368227) (lf 1135020368882270286) (lf 9003056044246666379320) (lf 1368227)) (node (lf 42336231399437) (lf 5100797998) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880275) (lf 105015977410596) (lf 16577880275) (lf 16577880275))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 936830091722522644) (lf 9887797105876965343236)) (node (lf 92487031319406406267060242) (lf 100060658843664) (lf 9003056058540317540434) (lf 92487031319406406267060242)) (node (lf 2007251) (lf 1135030263480287328) (lf 2007251) (lf 2007251)) (node (lf 141303956283577) (lf 1044940129259290680) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99516339626117) (lf 107212585173016) (lf 1044932977064558628) (lf 99516339626117)) (node (lf 12416639157) (lf 1134990677302951960) (lf 12416639157) (lf 12416639157)) (node (lf 15101206689) (lf 1117010363385823308) (lf 15101206689) (lf 15101206689)) (node (lf 2056431) (lf 1044950569250971730) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 123158390014048) (lf 6936804531906789441586) (lf 8043618171440365453450)) (node (lf 565315) (lf 98966516006940) (lf 565315) (lf 565315)) (node (lf 16712016103) (lf 945830694914506760) (lf 16712016103) (lf 16712016103)) (node (lf 3522847) (lf 8707628889501600137224) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3293529) (lf 6936777489418304241676) (lf 13221601413)) (node (lf 15503646887) (lf 1117015865977405536) (lf 8707773033276978577468) (lf 15503646887)) (node (lf 131405666967751) (lf 1135024762163740718) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905641320629) (lf 129749620613156) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13892706443) (lf 10939121680) (lf 6936804515414115024916) (lf 13892706443)) (node (lf 101716973740181) (lf 7516717072) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 1135007169977614390) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 1004411581708681284) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429659287) (lf 107212853313564) (lf 891820483057057828) (lf 14429659287)) (node (lf 67624059232299) (lf 8264961083723387158552) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925351) (lf 1135020364117442638) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 6567671468958578475016) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813389) (lf 107214598438966) (lf 7748524321546269409330) (lf 10805813389)) (node (lf 98531217821735768159698950) (lf 9150422815860589019164) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16846250155) (lf 860280996711710732) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 7674674271766769500168) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 8560136003903971360780) (lf 11208417415)) (node (lf 10994520702000933650442) (lf 83570400100368) (lf 8707773037675025088580) (lf 10994520702000933650442)) (node (lf 5436465169) (lf 1135007173736103990) (lf 5436465169) (lf 5436465169)) (node (lf 8121147479) (lf 1062954526560845862) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 119859854393360) (lf 7674728321559367811092) (lf 5570256915)) (node (lf 31339772796967) (lf 117655261069328) (lf 31339772796967) (lf 31339772796967)) (node (lf 991257) (lf 1135009369000869946) (lf 991257) (lf 991257)) (node (lf 114852675792889672658419772) (lf 1098986074036666436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31338296188937) (lf 4295344163) (lf 1098992666072973348) (lf 31338296188937)) (node (lf 35738222026781) (lf 963853888912982040) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 1135043453861691504) (lf 7315693637) (lf 7315693637)) (node (lf 3482023) (lf 6936642379230459625480) (lf 3482023) (lf 3482023))) (node (node (lf 1319063) (lf 13086851136) (lf 7231970454783723536440) (lf 1319063)) (node (lf 581641) (lf 8043744272225569259548) (lf 581641) (lf 581641)) (node (lf 1957999) (lf 1044957718492545036) (lf 1957999) (lf 1957999)) (node (lf 3277113) (lf 8560172030501967134728) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 9002956938666584981512) (lf 1204357)) (node (lf 4362346513) (lf 13087146060) (lf 7748542339243313807416) (lf 4362346513)) (node (lf 129207314800843) (lf 100059853537326) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986913395) (lf 945860935041040404) (lf 7986913395) (lf 7986913395))) (node (node (lf 11476787339) (lf 3252619) (lf 8707800028486463782924) (lf 11476787339)) (node (lf 61026049810447) (lf 138546786975760) (lf 8707800062571324244042) (lf 61026049810447)) (node (lf 1728595) (lf 136351522422860) (lf 1728595) (lf 1728595)) (node (lf 66528440295481) (lf 945860937054306354) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 86321931657363) (lf 107212584779800) (lf 801734195516096548) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 9297861658262689251352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553499271324) (lf 1117015860944044096) (lf 138553499271324) (lf 138553499271324)) (node (lf 1056863) (lf 1098989367538212938) (lf 1056863) (lf 1056863))) (node (node (lf 6107144219) (lf 100067638272054) (lf 7674674290458467172394) (lf 6107144219)) (node (lf 516151) (lf 819740897712652316) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 882810539452432392) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 1098953083654012936) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 891789696731217932) (lf 2483101701)) (node (lf 160535408844834) (lf 117658683834454) (lf 7674728343549600366652) (lf 160535408844834)) (node (lf 59928820162573) (lf 136347495432238) (lf 59928820162573) (lf 59928820162573)) (node (lf 16309182643) (lf 108864469516324) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537246859) (lf 3473791) (lf 6936723450620822208532) (lf 10537246859)) (node (lf 102816485367955) (lf 1116992771199516688) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443400341) (lf 837769590544482358) (lf 16443400341) (lf 16443400341)) (node (lf 9445854497302812360888) (lf 882810542942093372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6641530511650192507012) (lf 89620667023388) (lf 882806686598234148) (lf 6641530511650192507012)) (node (lf 16711622839) (lf 98966247669784) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 1135026961187029068) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 1098993765584724050) (lf 2023615) (lf 2023615))) (node (node (lf 18143888187405) (lf 136351522422851) (lf 7305757427780161077298) (lf 18143888187405)) (node (lf 1614019) (lf 1008905283047260188) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 1044957718224109576) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 7231925392399170682888) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 7231952416195958210572) (lf 2617319431)) (node (lf 1908903) (lf 1135043458626453624) (lf 9002947960054632546364) (lf 1908903)) (node (lf 8781650092566125297862) (lf 1117015860944044078) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980582645) (lf 860285396503117862) (lf 16980582645) (lf 16980582645))) (node (node (lf 82209907356971112272592904) (lf 13087703056) (lf 7674674278363839266836) (lf 82209907356971112272592904)) (node (lf 134702322573461) (lf 117653516156944) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951382) (lf 1116992771199991862) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250171) (lf 936856480001851455) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 1008895937198424092) (lf 1044942872669356068) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 837753097870065688) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990891) (lf 9298140915524447191126) (lf 1990891) (lf 1990891)) (node (lf 17249018081) (lf 7305541231908302716936) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684861581) (lf 107214866481210) (lf 7748542335944778924082) (lf 12684861581)) (node (lf 1035945575865442498) (lf 85769423683612) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930667) (lf 860290892316508172) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162419) (lf 9002839845076273135624) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3178861) (lf 7674728317161321299980) (lf 1122313)) (node (lf 90068884532267569981440010) (lf 98966515712016) (lf 9002947964452679057476) (lf 90068884532267569981440010)) (node (lf 6510223437) (lf 1008908583192756282) (lf 6510223437) (lf 6510223437)) (node (lf 7986798679) (lf 882798991828877354) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 7516741648) (lf 7674737328758622568468) (lf 10403094675)) (node (lf 65424767508519) (lf 1117015860944044048) (lf 65424767508519) (lf 65424767508519)) (node (lf 12765696389844703002650) (lf 1135009369001164858) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 139105067245805) (lf 1044943972181000255) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101715094462613) (lf 10939367470) (lf 1099008059235991588) (lf 101715094462613)) (node (lf 1423172670715281436) (lf 1116976278525280280) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 6778560549) (lf 860264503768612872) (lf 6778560549) (lf 6778560549)) (node (lf 3457287) (lf 7674512142180183867400) (lf 3457287) (lf 3457287))) (node (node (lf 1269911) (lf 123158389325888) (lf 8560136028093227171896) (lf 1269911)) (node (lf 5436383241) (lf 981870488190664732) (lf 5436383241) (lf 5436383241)) (node (lf 7584210991) (lf 1098955282677751820) (lf 7584210991) (lf 7584210991)) (node (lf 3506491) (lf 7674737322161552801800) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 666609713080860684) (lf 1204359)) (node (lf 15100813469) (lf 136352529055820) (lf 7748569360841078079544) (lf 15100813469)) (node (lf 981897982089117834) (lf 1116992771199516718) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986896947) (lf 1044957719029415956) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624500363) (lf 3187075) (lf 8707908114877520871436) (lf 13624500363)) (node (lf 1466419) (lf 12080218128) (lf 8707908148962381332554) (lf 1466419)) (node (lf 12470404365078690807826) (lf 113261778174030) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 846777891391242296) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537312403) (lf 107212584878104) (lf 936842186350477348) (lf 10537312403)) (node (lf 66524816023607) (lf 83567179055128) (lf 66524816023607) (lf 66524816023607)) (node (lf 778319) (lf 1135043453861691456) (lf 778319) (lf 778319)) (node (lf 909407) (lf 1044949475577888848) (lf 909407) (lf 909407))) (node (node (lf 10537361555) (lf 12080930880) (lf 7674728333653995716650) (lf 10537361555)) (node (lf 35738222010401) (lf 963856087935991836) (lf 35738222010401) (lf 35738222010401)) (node (lf 16040911015) (lf 891787499385962504) (lf 16040911015) (lf 16040911015)) (node (lf 3473693) (lf 6789167505832317108232) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 1062926485121433612) (lf 4630618117)) (node (lf 1368103) (lf 1135024766928781398) (lf 9002893916859104002108) (lf 1368103)) (node (lf 12249124497688531337228) (lf 119852807847982) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 68727597867109) (lf 114362027737124) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1140973575) (lf 10939293742) (lf 7231889370199221420052) (lf 1140973575)) (node (lf 133602945163411) (lf 1008908577555300368) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443285653) (lf 100060658925622) (lf 16443285653) (lf 16443285653)) (node (lf 1153058410180968632) (lf 936852082962071612) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3691192343) (lf 878301993364799516) (lf 945857082320945188) (lf 3691192343)) (node (lf 136901614280857) (lf 1008905282778824728) (lf 136901614280857) (lf 136901614280857)) (node (lf 942187) (lf 138546787516492) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 1062977070374420584) (lf 8658067577) (lf 8658067577))) (node (node (lf 10477894764999764770828) (lf 138551552802940) (lf 7305793456577180106802) (lf 10477894764999764770828)) (node (lf 1613893) (lf 6863008536317934354460) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 1098983321566609416) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 7748434226463977652232) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 7748461250260765179916) (lf 4765048839)) (node (lf 1515657) (lf 819738698689216528) (lf 7453376426261984362564) (lf 1515657)) (node (lf 8781650092016033906830) (lf 1135043453861691438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114357) (lf 882810541465698342) (lf 16712114357) (lf 16712114357))) (node (node (lf 10035389081661512712200) (lf 10939269136) (lf 7231970434992514236436) (lf 10035389081661512712200)) (node (lf 134702859460757) (lf 136347495530512) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967255) (lf 981886979388473402) (lf 8120967255) (lf 8120967255)) (node (lf 68727732084845) (lf 945863680263340100) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13745439023113) (lf 1116982328255512604) (lf 936857579513495588) (lf 13745439023113)) (node (lf 102816351084699) (lf 9297996766251510611992) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 1117010363386036310) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 8559919828922833928200) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 963877535123947578) (lf 8560226096787239862322) (lf 778273)) (node (lf 5436399685) (lf 963856087936237596) (lf 5436399685) (lf 5436399685)) (node (lf 13429788193594314408036) (lf 891789698409218060) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3309875) (lf 7674692286165279014920) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10268778629) (lf 3285391) (lf 9002893890470824935436) (lf 10268778629)) (node (lf 1053944578863022218) (lf 1008892084880637968) (lf 9003056050843736145988) (lf 1053944578863022218)) (node (lf 53331750395921) (lf 12080218176) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130791) (lf 1044940128319766570) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 138549404860432) (lf 9002920916466635718676) (lf 12013756563)) (node (lf 65424633258007) (lf 1135043453861691408) (lf 65424633258007) (lf 65424633258007)) (node (lf 16846119115) (lf 119852807848000) (lf 16846119115) (lf 16846119115)) (node (lf 16980598973) (lf 1062958370959122502) (lf 16980598973) (lf 16980598973))) (node (node (lf 101715094446217) (lf 119857706909742) (lf 9002812839971183280166) (lf 101715094446217)) (node (lf 12685107381) (lf 963853890657894424) (lf 12685107381) (lf 12685107381)) (node (lf 16443613413) (lf 666607518017028104) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 9002677715489687502856) (lf 3178765) (lf 3178765))) (node (node (lf 1564823) (lf 136352529055808) (lf 7453367412465659838520) (lf 1564823)) (node (lf 860241) (lf 1134992876326748188) (lf 860241) (lf 860241)) (node (lf 16040911055) (lf 860280997248581652) (lf 16040911055) (lf 16040911055)) (node (lf 3277117) (lf 9002902895471056437256) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 155655) (lf 3473729) (lf 9002920909869565952008) (lf 155655)) (node (lf 2214830105) (lf 117653516156963) (lf 9002893914660080746552) (lf 2214830105)) (node (lf 50033081294923) (lf 12080218158) (lf 50033081294923) (lf 50033081294923)) (node (lf 111225898279995991999184976) (lf 882786897200971796) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5033271307) (lf 3506545) (lf 8707754992490189996044) (lf 5033271307)) (node (lf 1548429) (lf 4295344144) (lf 8560226107782356140102) (lf 1548429)) (node (lf 62128917192721) (lf 136351522422848) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 860290894866645042) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944596496403) (lf 107212584632344) (lf 8707908119275567382548) (lf 15944596496403)) (node (lf 101717107957911) (lf 702645109048705048) (lf 101717107957911) (lf 101717107957911)) (node (lf 2072795) (lf 113257214492736) (lf 2072795) (lf 2072795)) (node (lf 17249050813) (lf 1004417079669555274) (lf 17249050813) (lf 17249050813))) (node (node (lf 828746454143238280) (lf 10939662382) (lf 7674728331454972461094) (lf 828746454143238280)) (node (lf 12685058205) (lf 1008889886931681304) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 860278797419986952) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 846751500763168776) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597579) (lf 3244363) (lf 7674512144379207122956) (lf 1597579)) (node (lf 319523) (lf 1008919579315667022) (lf 8707809059874974351416) (lf 319523)) (node (lf 59928820162635) (lf 102262098051118) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846332147) (lf 105014769303588) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944059559941) (lf 3473789) (lf 882786895388770324) (lf 15944059559941)) (node (lf 11289920815357227327522) (lf 136351522422800) (lf 9003056057440805912656) (lf 11289920815357227327522)) (node (lf 14698569875) (lf 1117012566435889242) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554745) (lf 909828286174543928) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 99516071190661) (lf 1008895936929988632) (lf 909824986230177828) (lf 99516071190661)) (node (lf 11511308769138242404376) (lf 1008889885857529880) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1843297) (lf 981902372551442508) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 1098992666073096272) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 117660831875158) (lf 8560226092389193351210) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 1134992876326207516) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 936823495659749384) (lf 1908841) (lf 1908841)) (node (lf 3440927) (lf 7674611221371986198536) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 7674593209172499939340) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 123156241973344) (lf 7674755365147364638780) (lf 10847144907794593103878)) (node (lf 114912858300615) (lf 1008923970718318638) (lf 114912858300615) (lf 114912858300615)) (node (lf 1675407238955417700) (lf 127550328922148) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 3154239495) (lf 107212584452112) (lf 7674647256766074994708) (lf 3154239495)) (node (lf 8929061900174174208146) (lf 113254932676624) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5839151127) (lf 1008906378532192310) (lf 5839151127) (lf 5839151127)) (node (lf 8255135803) (lf 1098981670956818492) (lf 8255135803) (lf 8255135803))) (node (node (lf 10268893331) (lf 85767007526940) (lf 909830483788398628) (lf 10268893331)) (node (lf 33539064487963) (lf 819738699360550936) (lf 33539064487963) (lf 33539064487963)) (node (lf 1990885) (lf 1008919573745631310) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 1099008066416705644) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361549) (lf 107214598144054) (lf 8707746006181656166450) (lf 10537361549)) (node (lf 5839118407) (lf 837755297698627612) (lf 5839118407) (lf 5839118407)) (node (lf 16040943819) (lf 105012755988492) (lf 16040943819) (lf 16040943819)) (node (lf 3260715) (lf 7231952413996934955016) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 7305757406889440149516) (lf 13355786375)) (node (lf 1400875) (lf 963853888912556048) (lf 7674755369545411149892) (lf 1400875)) (node (lf 44535523155985) (lf 1008906384169500726) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298276040563618513076) (lf 945860936248999974) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5570207763) (lf 117658683621392) (lf 8707709960891962720276) (lf 5570207763)) (node (lf 1098981675319574676) (lf 1117005965339246608) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 991329) (lf 1008908577555447866) (lf 991329) (lf 991329)) (node (lf 70926889492541) (lf 1044957722250641476) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 31337759285257) (lf 100066497314862) (lf 945870276460675108) (lf 31337759285257)) (node (lf 9224227824150619963546) (lf 1116976278525181976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 9298276025712291807322) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 6272559592575707807752) (lf 3318163) (lf 3318163))) (node (node (lf 778255) (lf 1116994973108994106) (lf 8707908135768241799218) (lf 778255)) (node (lf 7047094343) (lf 1134992876326453276) (lf 7047094343) (lf 7047094343)) (node (lf 16980484331) (lf 945832893937762316) (lf 16980484331) (lf 16980484331)) (node (lf 3506487) (lf 7305793433487435923464) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 9002947931467330224136) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 123156241842252) (lf 8707755016679445807160) (lf 2214797329)) (node (lf 99740291179273090748661770) (lf 12080513070) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13577380161132323209296) (lf 909832138022010900) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10403029131) (lf 3277173) (lf 8707773006888699510796) (lf 10403029131)) (node (lf 129754989936780) (lf 123151745138704) (lf 8707908146763358076998) (lf 129754989936780)) (node (lf 15034097870) (lf 119858847760460) (lf 15034097870) (lf 15034097870)) (node (lf 2039929) (lf 1004410480989077554) (lf 2039929) (lf 2039929))) (node (node (lf 1243006692703223812) (lf 83567178965016) (lf 846767993437601828) (lf 1243006692703223812)) (node (lf 7010591510958326464662) (lf 8264843990133075312664) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843357) (lf 1117010363385823296) (lf 1843357) (lf 1843357)) (node (lf 16980484285) (lf 1044957722653294666) (lf 16980484285) (lf 16980484285))) (node (node (lf 1946378259) (lf 138549404860462) (lf 9002812842170206535722) (lf 1946378259)) (node (lf 1564735) (lf 1134990677303492632) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 828737104602660872) (lf 7986798631) (lf 7986798631)) (node (lf 3424531) (lf 936823494652755976) (lf 3424531) (lf 3424531)))) (node (node (node (lf 1089541) (lf 3391821) (lf 828739301008506892) (lf 1089541)) (node (lf 1400995) (lf 981902379597906006) (lf 9003074058645175894072) (lf 1400995)) (node (lf 59928551710733) (lf 117653516058670) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880243) (lf 107764957872164) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797112474236461066) (lf 3383707) (lf 1044916484390027284) (lf 9887797112474236461066)) (node (lf 102816619602099) (lf 927841584031383568) (lf 9003074072938827055186) (lf 102816619602099)) (node (lf 1728661) (lf 136351522422896) (lf 1728661) (lf 1728661)) (node (lf 136905641238713) (lf 1044936275599810616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312389) (lf 1116982327987077144) (lf 1062947375842476068) (lf 10537312389)) (node (lf 101717107974297) (lf 819754098428919832) (lf 101717107974297) (lf 101717107974297)) (node (lf 141302345375905) (lf 1008926169741606988) (lf 141302345375905) (lf 141302345375905)) (node (lf 2056383) (lf 1044957723190165586) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 12080930928) (lf 7231952437086679138354) (lf 1286173)) (node (lf 581699) (lf 98966516105244) (lf 581699) (lf 581699)) (node (lf 16712016101) (lf 1044909887320481800) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 9002776794681489833992) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3342681) (lf 7231925394598193938444) (lf 13221666949)) (node (lf 1035927981061849222) (lf 1135030264486920288) (lf 7748569363040101335100) (lf 1035927981061849222)) (node (lf 114912858267791) (lf 1117012562409111598) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980549875) (lf 134153237332004) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706439) (lf 13086605328) (lf 7231952420594004721684) (lf 13892706439)) (node (lf 134702591025331) (lf 136347495432208) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 963870383332311094) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 909834889686761540) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 927848736091652124) (lf 909834881834975268) (lf 12282159251)) (node (lf 32439015923739) (lf 819738702581776408) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 8265123247394833252438) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 6789032397843495747592) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914386137229) (lf 1116999922186387510) (lf 8560181060790966075442) (lf 103914386137229)) (node (lf 127008023109831) (lf 85767007764508) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 765688908842614796) (lf 15772246187) (lf 15772246187)) (node (lf 3457327) (lf 7748461248061741924360) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 8707709956493916209164) (lf 13355901063)) (node (lf 10994736881380318601250) (lf 1116976278524854288) (lf 7748569367438147846212) (lf 10994736881380318601250)) (node (lf 62128917192783) (lf 102266661503034) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147447) (lf 1098983323579875366) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 123156241842192) (lf 7748515297854340235284) (lf 5570453523)) (node (lf 31339772796951) (lf 1117010363385823248) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549304248956272664) (lf 9150548933142830039098) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 14020102025499227619388) (lf 1098986069003329604) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3825410057) (lf 10939269166) (lf 1044950569250865188) (lf 3825410057)) (node (lf 68723839311931) (lf 981868287690899480) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 105014501302310) (lf 7315693605) (lf 7315693605)) (node (lf 3383707) (lf 7231790284410349322248) (lf 3383707) (lf 3383707))) (node (node (lf 1319055) (lf 117658683621440) (lf 7305757431078695960632) (lf 1319055)) (node (lf 7047012361) (lf 8265105201110486532124) (lf 7047012361) (lf 7047012361)) (node (lf 7584211051) (lf 1062954524816015372) (lf 7584211051) (lf 7584211051)) (node (lf 3359035) (lf 8707745983091911983112) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 8707908112678497615880) (lf 1335429)) (node (lf 6509830161) (lf 136347495530531) (lf 8560199078488010473528) (lf 6509830161)) (node (lf 120410416439435) (lf 100060658843694) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255348851) (lf 945837291984273428) (lf 8255348851) (lf 8255348851))) (node (node (lf 13624270987) (lf 3424633) (lf 9002947933666353479692) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 100067638165520) (lf 9002947967751213940810) (lf 11142328850567594852390)) (node (lf 50033618214931) (lf 138550545711180) (lf 50033618214931) (lf 50033618214931)) (node (lf 8658034805) (lf 1044940128856637490) (lf 8658034805) (lf 8658034805))) (node (node (lf 99516071190675) (lf 83567984271384) (lf 846770192460890148) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 98966247424024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1135030259721961536) (lf 794719) (lf 794719)) (node (lf 1007727) (lf 1099000918181838922) (lf 1007727) (lf 1007727))) (node (node (lf 3959644179) (lf 102266662314042) (lf 8560118005998136262698) (lf 3959644179)) (node (lf 516143) (lf 837755296490569756) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 882780300131205128) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 7231871349203642138632) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 909804095509135372) (lf 4630585349)) (node (lf 1315106069256880132) (lf 117660831318102) (lf 7748515319844572790844) (lf 1315106069256880132)) (node (lf 59928551661581) (lf 138546787123246) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 108858027065380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537246853) (lf 3506559) (lf 7231871355800711905300) (lf 10537246853)) (node (lf 133603213615283) (lf 1135007169977434128) (lf 133603213615283) (lf 133603213615283)) (node (lf 2007237) (lf 837769591349788726) (lf 2007237) (lf 2007237)) (node (lf 1153058410315284664) (lf 882808887433527356) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 98966986522652) (lf 891813885987192868) (lf 1237015)) (node (lf 136901614297241) (lf 927840489486008344) (lf 136901614297241) (lf 136901614297241)) (node (lf 827459) (lf 123152819290188) (lf 827459) (lf 827459)) (node (lf 1958079) (lf 1099000918718709842) (lf 1958079) (lf 1958079))) (node (node (lf 33537319477269) (lf 138550545711139) (lf 7674692309255023198258) (lf 33537319477269)) (node (lf 1630403) (lf 98966516400156) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 1062954524547579912) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 7305712368694143107080) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 7305739392490930634764) (lf 4764803079)) (node (lf 12416508041) (lf 702645106632753168) (lf 8560235109484052758588) (lf 12416508041)) (node (lf 8191291231262545068174) (lf 1135030259721961518) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028021) (lf 860288695038050342) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10035389073414974177288) (lf 100066497314832) (lf 7748461254658811691028) (lf 10035389073414974177288)) (node (lf 103916265447573) (lf 119852807847952) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553853078) (lf 1135007169977909302) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846119099) (lf 936856481008582724) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 1008913529384468508) (lf 1062957271447273508) (lf 14429905047)) (node (lf 103916399648939) (lf 837753098675372056) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925315) (lf 1008923971792142422) (lf 1925315) (lf 1925315)) (node (lf 141304157634784) (lf 7453115184498247565320) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 6936696433977169445004) (lf 102265520750650) (lf 8560199075189475590194) (lf 6936696433977169445004)) (node (lf 963883583311200390) (lf 1116978477548437532) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68726792478797) (lf 882810539720867852) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195187) (lf 7231970428395444469768) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1677860873) (lf 3244397) (lf 7748515293456293724172) (lf 1677860873)) (node (lf 12550758539) (lf 837755296490422288) (lf 8560235113882099269700) (lf 12550758539)) (node (lf 7583965261) (lf 102266661896250) (lf 7583965261) (lf 7583965261)) (node (lf 7986798647) (lf 1004410480452206634) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 13087146000) (lf 8560181044298291658772) (lf 12013707411)) (node (lf 65424767508503) (lf 1135030259721961488) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765696389844702937114) (lf 9298276008120105762874) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16980599029) (lf 1044943978019749958) (lf 16980599029) (lf 16980599029))) (node (node (lf 101715094462601) (lf 13086851118) (lf 7231889380094826070054) (lf 101715094462601)) (node (lf 1423205656265465914) (lf 1134990677303197720) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15906709733) (lf 630578720997998600) (lf 15906709733) (lf 15906709733)) (node (lf 3490055) (lf 7748299118475156291592) (lf 3490055) (lf 3490055))) (node (node (lf 1269903) (lf 10939662400) (lf 8707709980683172020280) (lf 1269903)) (node (lf 860229) (lf 9150593952646429409308) (lf 860229) (lf 860229)) (node (lf 7449927727) (lf 105013292859412) (lf 7449927727) (lf 7449927727)) (node (lf 3522875) (lf 7748524298456525225992) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 6789068428839538032652) (lf 1335431)) (node (lf 15100813465) (lf 138549404860492) (lf 8560226100085774745656) (lf 15100813465)) (node (lf 1053955576127045770) (lf 1135007169977434158) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8255332435) (lf 1062954525352886292) (lf 8255332435) (lf 8255332435))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 9003056020057410568204) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 113261777895440) (lf 9003056054142271029322) (lf 32439284424723)) (node (lf 12470512451469747699730) (lf 1008923976355545174) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121131065) (lf 882806686598291512) (lf 8121131065) (lf 8121131065))) (node (node (lf 12147925139) (lf 927848735823216664) (lf 1098971775351734308) (lf 12147925139)) (node (lf 66524279136281) (lf 83567984361496) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 963883575726948428) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 1044949469739343952) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 12080144448) (lf 7748515309948968140842) (lf 10537361547)) (node (lf 70922862567481) (lf 981870486713909276) (lf 70922862567481) (lf 70922862567481)) (node (lf 16577781959) (lf 1004411577682149384) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 6936741458422261956616) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 1098955282677268492) (lf 2483200005)) (node (lf 30239724199943) (lf 1008926176385433690) (lf 7453376421863937851452) (lf 30239724199943)) (node (lf 1695823) (lf 123151745384494) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 114355585286180) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3154255887) (lf 13087703075) (lf 8560054943508725055508) (lf 3154255887)) (node (lf 133603213598867) (lf 102262098051088) (lf 133603213598867) (lf 133603213598867)) (node (lf 134154513055892) (lf 1008906378532094006) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056315) (lf 945859282216828988) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 837759151358033948) (lf 1044936275599491108) (lf 5838675991)) (node (lf 16711622809) (lf 98966247964696) (lf 16711622809) (lf 16711622809)) (node (lf 942147) (lf 1135043453861691468) (lf 942147) (lf 942147)) (node (lf 8658067569) (lf 1099005865245966440) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478020867438799962132) (lf 837769597188259894) (lf 7453367409167124955186) (lf 10478020867438799962132)) (node (lf 11953940561512599404548) (lf 819740898383806492) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960235) (lf 1098953083654496264) (lf 16040960235) (lf 16040960235)) (node (lf 3227943) (lf 8560090965708674318344) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79187223900077411688054791) (lf 3408225) (lf 8560117989505461846028) (lf 79187223900077411688054791)) (node (lf 1908921) (lf 837753097467133968) (lf 7674737355146901635140) (lf 1908921)) (node (lf 1712209) (lf 837769598329110582) (lf 1712209) (lf 1712209)) (node (lf 16980549861) (lf 882796792805621798) (lf 16980549861) (lf 16980549861))) (node (node (lf 1204243) (lf 13086752784) (lf 7305757411287486660628) (lf 1204243)) (node (lf 846777897163571348) (lf 138546787221520) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6510272537) (lf 1008908577555349562) (lf 6510272537) (lf 6510272537)) (node (lf 68727732084797) (lf 1004418178778546244) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31337759301653) (lf 1116999920441557020) (lf 1044943972181000228) (lf 31337759301653)) (node (lf 138001260109995) (lf 83567984508952) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 1135024762163953750) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 8707493781512778776584) (lf 3227907) (lf 3227907))) (node (node (lf 221207) (lf 981891933633462330) (lf 9002947954557074407474) (lf 221207)) (node (lf 581701) (lf 981870486714155036) (lf 581701) (lf 581701)) (node (lf 13429734148749317144652) (lf 909832137485139980) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3326259) (lf 7748479262460251439112) (lf 3326259) (lf 3326259)))) (node (node (node (lf 83572078723204) (lf 3375473) (lf 7453376395475658784780) (lf 83572078723204)) (node (lf 1548459) (lf 1116978477548142608) (lf 9003074065242245660740) (lf 1548459)) (node (lf 62127843418129) (lf 117659824472128) (lf 62127843418129) (lf 62127843418129)) (node (lf 16712130775) (lf 1044928579018416170) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 138551552344080) (lf 8560226080294565445652) (lf 14161240211)) (node (lf 65424633159703) (lf 702645107840745496) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698504347) (lf 123151745384512) (lf 14698504347) (lf 14698504347)) (node (lf 141304224719085) (lf 1098987173548294214) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 101715631349897) (lf 119859854393390) (lf 6936804525309719674918) (lf 101715631349897)) (node (lf 103916399665309) (lf 9150548914451132366872) (lf 103916399665309) (lf 103916399665309)) (node (lf 15906676933) (lf 1004384089891045384) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 747672307484622856) (lf 3244301) (lf 3244301))) (node (node (lf 1826967) (lf 138549404860480) (lf 7674728341350577111096) (lf 1826967)) (node (lf 663561) (lf 9298275991627431346204) (lf 663561) (lf 663561)) (node (lf 131407344877774) (lf 860285395295158292) (lf 131407344877774) (lf 131407344877774)) (node (lf 3350935) (lf 7674755336560062316552) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p35709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed41e153b5809a4b6a07ac39901e91176292845c88470ee4211441d8772107220dc3b908354b1e11892c688af149422b44558a4a115222dc52508b50c461cd8310862b0e6c18a431787360c5a1b4c39906d10d8e1cc836286c30e641b0424f845a093a160c23105810b1611882c489530eec25443db876e0f6a26cc52309b1135e29184d689ab148c26a430f87360c3a189c39b06250b2611882c8858708c416142c784620b1a13ec22f04f90f661db83d887ab0edc1ea43d7876e0f5a20fc3b9083d10861dc842089a3148c26844d38a46134a280c5210a014e8619b93a0a5fb148c97e533384624cca986c39b26194ece02692e6a76315e4333479991321e629d7c12503051e963d281e8a75b153c33347e391321f8a9d5d3a70c894ea60d081d6a74f205444853a58f2a22429d1c2310d9a1b2416453a187361a040a58312a573069c95c539f84160db49cec193037d4e6e1068867037e1e8640687a0a7331b341b153978736052c18748979132225a9cac3bb076a12fa9c9c19f016a075a677cd0f06da33ba9c8c3b90b9e157a1b2c39906c94e3e0f581f503011f2e2db80850a8209c443885a18ffe1f2a2cec5a10b3a1ce2154c22b05514e3610d8180a7171b341b252ef9a062f941b68cea8ef7216c3bd47cda5de1f329c4c0bf05351dae2c7861d05f61504124876b10e10d9e1cc8366a70f0e643668366a70b08a4042826ca70708a40428272a17705bc0b4901e98d73e740b490ba96832d049c18c61064231aa9c1c31b063e321a5a0cb41165e0c7459953818e561c8435d537f8e7e1bba9bec14d09a94dee1cc86270c560da2972c3b10b7a4b949ba5379807a0efa9bbc1eb03ea060a9bac229011609ca1dfc56d077d1d6e21b856d0b6e0eb41148085007a1d6a40ac85b10294dce0f581f50311218e073803f25fe210e97b810e8f2b216c3ca4239844a210c43e87b504711f1640b87978ffe1e5a3dfc54d0a9e1b623cdc5450a8e1b623c4c74f06da082c0cd839310ba217c43188af114a21943f7879b10124cdc0df92b3053a041418c82e28ce7121c10b874b0a2e17d41cb80bf0686217443088af110a1e8c3e688ad0f12220c9b8829b01b2036c306860f04ce163402a8085006216dc2b182730f921f1442d88950eca21ac3df800f0a8209240a0867303d21c7c0c686bf06cd4dc62fa8397017e0a629b7c73f0d82176c378860d11462294440536d8e860e929b5c5170e96121c29453698ad64d9e01a92baa653021499453278ad64c9a9b2c56f0b6e08a4042932304e24d8e97587aea6c31f543c8535fa52a1d4439c46b182de05a486746a98d521ac439c535d82d2043a9adc08b04e11f5644e87d48317062c2b9856f24fd062e8ab856b22b1061e0c381ed03154d6608084a886030e54180533987224ce215ec02d25960af41895357812610729aac80126a722bc3e653518a2e14a40de934f90be4d36452879aa69705340c45345a5de20d294ac6cb0d92157a844d08924e64d149335089a11210b42159094a1134a5421b9088a693078406c5347832a13da9a2c42f085641d29a1c09308414d067f5900d086e3d6299fc51704324ce4294933d90124cee4328862a67308641d453378d8e066c1a953358a420e6436b87388787013c1e153338c6a0404162533181ca0442997c56904711de63d8889f0ef11af602280b88d731af439186b8a65b21dc3d9532b8096074405c5329806210d406880aca64f1ba42f153258a92150c1ec4235844a08d2991c225007608ea990c5b50bbd4c7e087931d82b601fa3b3d317102a1d9c3db931b80864aea98cc1af02214c5e1d683bea62b16dc2ef531384360612408c5e3102221de44a8876a6231ba4323530f90ea177a3e1c7b725751d8e3b1888f0c8d1d6e13987c30eb6203c1df530d8d16055c1895307811e4c1a411c823113a203a985c43f09194c26411889d0f5d08de01e82290aea08da983c01b0026023403f930582f205cc10153038ae201041df530181ce044297fc57304754bf6345815709a94bee1d9861901ce128297cc11125ef1ed43c9c87d0f254bd6411889d0ef94bce35286ab0e7114c628f85308bcb0ee497945e18bca14cc2f052f38b9e027420f40f58daa0d8a079c0f501e6080a962c3b5088e0f0c2a2841e8f8308c416a92c488b3149422c476b8ed61f0240fc85b103d4bc638f860f115a4bbe457887ea5db227441148198eb62062418c88510614bae44e87c2a5d3053410148738ec6210a3aec75d10e54b9e2bd92da8fb71d8c3ed481b8eba206a3ebc827112a21023dec7bd113e1f5a972c40f25c720ac3e452e1806e00d40188033203a12e481952df8e7e183a96ec89f0f794b6e1da83c2a5b30a1c8a5482b8ece20aa3ddc89d0f754b5e3dd889d0fd11f663ec92d5912a1f12969c0dd25a32184967c8850f114b360a8815500594b2e0a9814f00594b260a4814700591dbe05f80da874f0e441d3476d8bea11ec3a58519017e085c294885d10c21dbc3b688510f12220c27b80d9085e1832963c2cd01ee0b12962c0f70c560b12961cb751a72137c69652c1a582486421b91fca58310bc2169204a57f10dc91952bd87fa48e295dc225046d4ae6394872104ee0d9a95bc06900da080a95ad2b5256e00c401a901ca56f4ad47b1803b1e914ad60198039007e3d2a959c2190749) (ReplayFast.packedGroup 6 0x2a9e5dc8aa70a16325423e940e977332cc553945519562ee4643820b27d220243cf8373192a02a40e081950a06329aa2ac50b090e32baa29c7ff032a1b040f484c709e951460a58184a85f0e9c0e094258f3e2022a07c50d19554f462ed943098f31b1c44a4139827604e415487db0ec1067e0c98c78833b06740cf802c98f30dc4a124c11a59e1e8a285c50b0a1e50ba4dac87f0c191e663cc80da9367086c09281848a174f446598cab195e2a9ca178c110a1632523b6c0d9259e21849b5450ba81e26d44d9850b26d6329c3398c7903361b1c3b6544f8bc651363c1887aa86709f414753d1995632bc5538c11190e085ca0789b513664dac9e886732865512e3418738a893101ca23c5f9088551163688365288718bc39c54418bf20a62a1fc75d0f6150f641587a6a877019c03f54398daa0d9aa19c36f18f150bea1794330a1a32caa1bc759286b1ebc95d5433995e2a9c5dc8c950152082439f85db182250c605f85f525fd4fa61b993e8a85f2a9c5dc8c95195632bc054820926d6218496780d9017e304243ac37110e950b605f80d8a8571d04294540d86e65032a14d387284f099c9b854258d860d52974c52325d1508e3a19421874e1bc4090c88f1005045609081150059503e6578c95281e11fc553540f954e503c1c58c87042a0dac65793d9192a32cc2ed880711061cfc30685f51821507e03b80daa83b04940c3541b84324f42a0cc21906d64f42a07ccaf154e503c5dc820906d6321c9ed88090f161e7c64a80a926911e663cc8786a82f07849fe5415a6a61e12a09c6c7080e13daa08c0cb0889503e23f8c94a81b082ca04540b8dae140243ac6c303260e4c3a0820d0a2e217442f87ef269a223c1aa8353037e070437886ef116a02142db861b01ca02a42ef887525d61f543d58271055219dc2fb8868a813121c9e8540782960c4aa02c7d50f560aa433b85f110d1500e060844507de183aa00c0bf27f94ffe02580b8a7fb0e9c9eb80d8a7f717d49ed93f9a79618329fbc5db0e7e065436084070de24f8c27b53f58de21e863d088aaa7e707049de80d8a7e3066c27b53ef83de07ec0c153ed82960c529aed35d0a514d269a481c0a7d74f5c1d353e98e860e9a9f3c5f308854f962d183daa7c71ffc45453e18ade4f7e9db8713a65a178a308c797109d182e30887130c154f761068528a7b7082c9ecc74d074d4f5e3c58808a7ab1d3c1d353d38eb21e4408753d18e9e0e9c99ed33d0a514f3e441860ea79b07049a78528a797202c44453c9885e03729e3c529278b4cec44353c38f1a036a9e0c8350f094efe06d878d0c1d4ef6967879ca77721cc40953b98d8213d29c4c42d22a14de6088800901614db60fd8188a6bb1bc4447885ea6b74dac96880daa6a320543d35347805a04640c2533f80c2018c10153318eca1e9a969c48725a64daa997c1e910d94bfe06c860d0f1b1e3444452e58d822252959c0c101b522e6441860c8fef1fdc43348b7820218d416348b58dde15ac3784673873219ca3e5c2290f950af61cd82bc8ed7089c3b548b3841a4d42458c03326b922be2b99310915b0e4499f48a5886e4de2451c08b25c9227e1cb9388913b0e449b64863844a218a1dfc3ad077d22662de935a912b14649a34885807e4bfa432c5732575216e112932e90af010499842a584560a92119c22504650ea61c883a885330e5c14c426f845209ba139c22904e509d6114827484e308a413844138762104a3b7c2150edd14a628b852886070e541814249844e0922123c227048d0a6e1cb829a881f0ec42074297872e0a5a136c22904d90ab611582ac855708ac15542a784560a9a406c39125650e961c883a487470e441d143a187220e8224fc3b3093d0f361d783cc89370ecc24d449d87661272279c51909e513de28c84f688871474221478f901a1e3a405c80d10151fde40687f68fa720343e9478d901a1e320f4c86503d1017e432805e8f3f21943cf483390ca20ca41cc86510711ffe43288568f1721943c5400f8ffe003a3dcc7ff0f711e0e3ff87828fbf1ffc3ef476590b61d92426c85b10991e0642d8780908b216c4224769910a1da2441c885110520de44288368f9f22143e740f1913203c23b9c8990ee5223e45288a290a72294429482f914a20ba3f8c8a50fe121a645788688eeb22bc3ba4851915e214241ac8af10691fbe45787ee90fb21f4447484b90fa212a3fec87d0ff91fb643e87ec904f225441347fb912a1fea3bfc8950efd212644f88488fd7227c3f547ab913a1eaa3acc89d0eb120f644e883c8e3f22d438f487191721c7a437c8b10e3d21b645b871e90d722cc38f4869915a1c7a2a0c86d0a811eb643585408f5721a42a047a990e215023d3c86f0a8107a63d581e88f471ea40f4478f8f5a07a23bbc7a703d11dd63d181e881e31e3c078405f8eee017a3b8c77100bd1dce3b9805e8ed31dd402f400f8ed2003a3b2c765001d1d863b0800e8ebf1d7c00747598eb2003a11dc2250ad608ea1a9c39306a50d561c9835489eb146427a44458a3a1112206c3b1081910461d8841088170ec420544a1876612829ccc39927314df6291937ca72308bc9c8538b87324e2a9b5c21726d54ce63a79338a6eb16f49ba535787724d5a9acc63526b14d0e1dc9342a6070eb498153b78ade4c8a992c06726494cde1c993368787)) (q (ReplayFast.packedGroup 6 0x5014a59816d05a2395416e8e6f0c3638942b992bb0f6a21f4322816d29660b7473782d70d3e395a0b6ce2529660e641cd816d1caa0b3416a80f71cae39bc16485730c2653aca0292bb0f6a21f4a76c69f0c895016712802f0086501472e54eb82da39541cc839b01ee0b243098e2529660b5473785731cb239b437494eb0ec61ed2a75ce251cde15cc11a4e658b6e399472954e990ee1772a5ec23329a602b20b6c26102d950162bb92da868f000400182730fb20aaa0b6ce251b0e00d472c816d05020a2c7298e6d068a15bc95d87b50ffa0ddc37484bb1cdd05b66c38e591c4a52cc6b78399071e0e6c6e5816d196a3084a028e6d051e4edc73294dd04ce1ed43d983470ffa21dc1bb93270dc21b9c73794e705b60bc472b5405873230846e58d870b4e174c67085f51572034444f87cd0c150d1e71293b70f6621dc2b785dd0bbe1ba421b94bd1cdd05b671280351cb2169c12f82331cae1ed43f6816d0d1e05bc195416d9c4a00d411987b310ee1ed43f687af068a394c1a48347073605b4a028cc19a320c7c66054059c4a52cc1418b651cda048c2b78e650bba0dc45ea416d9ca638941128d6f071e0a0c736856f1cca05b419583230cde1d14150829f29ce25c454387ab280a03442f8887f0c1d539e2fa94e5852e1f4c438416d871e058c0b694e7063e30d4a728acea9cf0e3c1cd8c151556539605f93710f9e1e8aa71c10f274a1912a70c62b0585537e1b68c7aa9bb10dca6dc4b91cb9536604280b09ccb0e642d985b504fa027473254d7868a53562db9382a96752cc71254d38efe1ecaa5ec4bd1cb952cea59825f297953465d68bab06de2eeaa62c69b0a1552f6a5e8d87080639aaa5ec25d296552d608792f710b552cea5e94b31cba52d4a62850aa99f15cca5dc03f2975531672b81fd03e2061434f84bd1cdd52d60fe872903e21cd40c284bd0d6d52cea5e815b0aea010c95d87b70f2a52d46fd94b3021d52d6a5e94b51caa15d402192bb0f5e20f4a6254cd8b2e0f6aa62ce570e521cd4a628e6f0d6e1a7c28554c5a98a142c25a8e6709c2532631180ef093d53160fe81f103121ca439a82610d7552f672b81fd07361cd45a094c5297a53242d684b71cba15d41fc83df2576361c73187b700ce0f6c3ca84d5299a12d46fd54cda966532e0b5810ea9930e6c72b8b41298f1ca439a86baa97b010c01f94bca98b0e6c72b8b4129871ca439a86b6a96b0e641cd82c30582517c31580df1bf639bc01f857325761edc3da879510fa043ca5a815b0d1e0d045a08e56a9831914a5fc87d0f6952f672e84bd1bf552ee08794b98f261ed495d54b78c361912a5ac39907360b0c309862b0c8a39baa59c3990736037c07282c11ca952c62b9861b295f1914a56c89329571ee495d54a98bea1832a53c3930d8621a2a52c74d27fb08549fe54a3901621c2a21c6332885528636186f0a93f00fc1194cdd815208240e048a78b024ed227bc5f5090a183a06ac63909ee338c06a8cdf157233842868ce50a063374360873d19b611fc2ed86eb114e220c30685f51841035666d80d51571511e2e285eaa793032ca2349d5829a060a06ac0d509ee338c31c847d19c227543318c6e93ab2f1410687470a522184441885f111e33942ed86eb0e2e16a430344f78cba31ba06ac6390a1e144c2848cdf19ca337466d87410d82035410284f681ab144c672850919ba1b042878cdf0e82336c31c80d516aa084c27bcab908fa50ac42f888f0dd6176c67040d58a2633942848cdd19b612ec1b5863913aa528403a86c10e82527ca15885d10be2184428888f259e1bac55c84f70142035405f8c2089ef01d40eb818d279213daa50c47d1571275625d836b13a627549bb818303ae4e4c05b92c8a93f085c55c549da6761ffc29481d909ed1de63bc92baa9371d4432a86b6a9331d5435b5497a7ae0ea2a4ac19329271b0c1a954918eaa1234298548f8f721ea2998c37126615236965802d05620c4aa3ec48128f9522e18f813d0cde0c0a6acc4ad0a012dee6ac8b8909c22dea6acc4e309da3562a44c4e909ce2c4aa43c4e9290d13660ab84d8a90f139c26d8b7ea90b13ac96140fb81fe03ec10154838262075aa10c7430d825082a40c3990342080aa3fc1a106cd2b9e573846d090a352a573caf908d62b9aa3ec4691a9551ee2d88264a8f30d54a3bc7f110054f5610c93d4a7e31b1c9f85475a8ea2bd457c847b15b951d6a3a847d090e34eaa3acd6908fe34e2a39c21526e21d349a98801075151c62ed873f041a11eca1588b926b951be104873f01524f424dac86913694d26104878b0f3e4d22968d2d101b104a60a2867903d21f9c1804119823204a40164c1198220362a36c4a309a951ae2be8666a8d3015412454678d821bc29fad3f5037d5196023807ea8c7053c1875461861e1a14163545f81ee0b02a2ec7ef266d516e0ab84d6a6bb1d049ae5347a68e06240c3812925914d1e03d807d25924d1aa2cc01d026920ee3c7883aa8af051433c932ea8ab01d406d53c1a782036a9dec0db277a06faa22c7a103814fd63cf87f4a663064c36193f5038122e64308717117132be02a858d266132ae3ca87c8992b09cc02a8aa78eca1f22285caa7192a142c657847b0a1e32aaa07c6d504f20d9a659c3992889329e023933f0059321e1b380cb04ce51025dcc59f07b5) (q (ReplayFast.packedGroup 6 0x1d43da887d1bae169ca7a8edb02da08f41328287059e3ad47768619115d54ce3dc82348bbf4cb42ef54ab8bbe52ac43d55318ade4d9aa97c5b70b6a39f4a858f0aaa5b3734a858ddeaa571f243c094d8aa0700fca818d7a9b370d14739416d82da09546cd55298aaa09f2a93c0e71e670e641cd94f5059218ac799552581ca039c71494f51c81548e3478644aa4302140438e732a163b3a052c0a50eb1547ea8f85690ace38baa8fcee30aea3912705c54d0bd5366e0b68e0b1b3554760778758aa370e641cd951981ee0b22a8bc43f091d54563478b4106823a82a89c5550ccd54461f08e44a87f50fc2d54e5787320e6c77694e11d15366e72b8d9b1dc63bdc12983e31b61543e048827c9d9302140564d9b9d92366c1298d949b37395c1f082531b353b2672b83ef07f63b22a86c54d049d542e1cc8eff8b9e027413e4e6d884e177a705c16d1c1615842bd85810736150c12780650732151c00e82c91cae39b46cd83eb1b6139b672b83ed1cd93a462db87aa9cdb3bdc71a8e911dfe00d42c4c61b0b11382e0b68e5703fa1cd470584d72a160f0c96d80491b3639b46bd52c3a58634a4a428b6caa1709540b655098f2a0442a83c5bd081d382e705816caa0b2dd4a7bd4f71995540e01a80331bed540634783411d09382e72b839907360f0c96d8011002a00bc127854f0b320b241f68ef71c1638d474881691cc94b0e26092c309ba13945b854fd8a9a107aa7bc31b063e340aa72c0e51cc64e9445854db89d6353a731c5651cc552d601a885aa967137c6b148ad8e9e22b2a02c4e509d62baa737caef14de137c57a4e6d9cda05ac1288d8c9cdb36c40f881fd03061ca439a84b7095636f43598dab0d36130c5bf4e6b895636aa733c51d019607a252eca5d063a2982732c0e52969398e30d85869cbb15cc79f4e598eca1eda72bc39b1cab168c038824e9ca7394c350869f1e7d394e756869b1d6538962e193429bf715ec1e14dcb80fe361e00d80b892871ebc3db87b325da1e0443b840f015a11cc2ef46e7a84a06fa0b6c16d1bf612e472e86e707be398a373c6e702da37ec4a18e6b097239742cb81fd0e6a13541fc83db00ce361a6b7c0870f6e2f163c080b09403111c2f2494382da37ec1fb94da8dcf05b42578dfa86f713e49a142f180ce0f6a0b6d4f705e21ebc3ea87b510fa389401f87b70f2a0444087837b02da1b9c737416d82da082ca5994050c8e19141b98743064239641d28e57100a0b2c3f18e5529160aa2373ce25007e53dca5982f10f6e1e5408781110f5e1f540b6816b1cae0b641678e591caa0db4733437ba9fa3892178d49f1c4905b61bd8e2502da39ac2b482f1007e4aec3db879529ee043c0ad86e71cba0fec6c383e1008a54121bdc37b1cba1b9e25b8e6f280a38940b68e6b0ad20bc401f8589a5761ed443e85878d3619121bdcdcb1c4a05b4735856905e200fc95d87b7102a0eb41bd88a51cd90dee1bd82891cb10dee1788105073207c40fc836b14023954a808dcb03ae06ec5e283451ca60a0c5008e5505e204140f881f906d654040eb83991b9606ec5e2834506920e6c5df82a11c4a05b47358569007e4aec3da87fd06f6250c5cc87af044a35bc1c78e6d1cca1b9c3d585870b125392a80ca011caa54041a29506aa030bc45008e552a0239bc712816d1cd615a401f92bb0f5e1f54a7b8e678556188c2568e6694032804a8155078502394a500ce2502da39ac2b482f1007e4aec3db879529ee0444a808e6f1c4a05b4735856905e200fc95d87b706e22802a81c39907365404737862b0592008c00a8e2502da39ac2b482f1007e4aec3da87fd06ea06bc0dd80b91b9554061b58e2502da39ac2b494b305e200fc95d87b510fa1edc3ca81050c72501417394f51cce4c040dd88af1b960a2c73642f182da39aca598dfb05e20b6c737869b1c4a52cc0b68e6b0ad208d43da887d1bf60bc416d95011cdd539e3da887d0c810bc672b816d1cd61a841784c15982a0c7c58e42f1a9ce0bc4a838c34a9cf0e64a838ce285e352cca8182d51caa395c712816d1cd615a411a87b50fda0c9417882dd1cb20d241a294e72a0f05b4a635505a876398aa73ce5302da39ac6b7838f05063464736860329cd540e712816d1cd615a472b82350f6a1fb43db87811ade0e64394838f07361cd473786b50d3a338c61a8cc3065604f413280751a322b3c2fa80bf113e083c3e8878b03d2036c0698193033211fc01d80b0aa03501432254ff8f261ed4a4f416d9c4a05b4a7ec5731cde15d425b8e5c94031e54a598e25007e53dc088810f040e08946b78399071e0e6c32e86631a3a28046728cc5186e522c0c9813d0fce07a406380c30ec905b6a7e8e6f1c4a05b401f92bb0f6e1e54a7b810f296607f439a865d095a135427684e31a1d53f6a028e2502da00fc95d87b510fa1edc3ca94fca80b186ca028e54a9fb05b4a7b8e25007e53ee32294f989da043aa7bc0e701ca399c72a94f587320e6ca79c1010c6a0b22a78c5c30bd553be2bd94eb80924b6aa6ec28705d150161cc839b0c26186416481011ccd05b66fd816d280a0a1c6e554059bf605b4a5994051cda399471282dd1cde15cc1688e5506d64edca6e87b310ee177ca75827f1ca553ae9db87b70f021ebc975803b26ca4e0c04294d9069e17d40568209113e06fc3cf87d0a80b) (ReplayFast.packedGroup 6 0x19541a05547850e375aa91ce8b02da3814aa382ed1d42527c7458e0501ca00fc1cd87af0f6e1ed441e879510fa043c0ad954d05ce3bb41a085730c36548aaa6c0e5095a3b6c311955caa8f039401f828b1dd20a1c140856f1d6a39cc95d83450f5e1f5415255458ae6186c95d82a92a831f543d75537885637baa93c20b285d53ee30d80e50f6e1ed43ca887d29f554462ba8043075a089c11f9436aa1f03bc31184a084830d14a968dcd01ca0eb41cd837106da543c6f78709198a30dc1508240aa1f10ac2da85e2848305b411383990481542e0b6822707320a841b68c050483090411f87a90eb216cc040827ca8f70bb419453618d5e0fdc74b4f3380120aaa714c5750086542ca9b8e0f1c3e4aec215954c9137202c44d428d8a6e38bc1468e2b04be391412e83fb1b0121e643e88788ff31f543fc4cbb90160ea265bc749075122361cc839b196a32ec1b98bbc8fbb0e641cd8c5f18c20db45d4463f978232f41b68cb6851b38a40b682ed1b8e18fc29a856d0ae2392c72787dd051a223425d8df6911b0394020810f26c20aa2146d5371c4e05b4176839907360c841468cb48fbb54dc71387dd051b0d141468e2c8fbb0e641cd8c5f0cba32e231fce290c7e37dc25d8e4f0fba12bc72047dd8c3605b417680ef05521f5444594ec8c7f38a40b682ed1b8e0394020863f1c821f7408787910faa0aa430d84ad1c9d1f766e381671b02011444680671c6a0984a88463f808203940b682ed0c460aa43ee87950222043c0d7815b02ce372c6c0453787320e6c79985371c5e371ca3d863f1c9e0b5431595470592005400e81fd03e20fe46c0818500fd22360ad816700fe360231fcf331b8e549c79994f51c8214dc6e3947b1c5e18fca8d8df707320e6c16480df003a22349889544911b18641d6888b112221f441e849f09822234aa09526911b05b411385b30a9a15041ed85911c6918fea9385552a1e389c2a3854f29ea390430c83ad02da089c2db888d000654946fb82d11c5a1ba4323863f111620543d593170b2210c42158e351c7a38e4a84c447091922362aa950f1c4e16dc2a3854f29ea390430c954f1bee0b4471686e90c8e18fc446884510ee1284a849326aa9f1554a7a8e410c325504448954f0c8d550630c9540aa9f1ba4aa2c2871c5951eea7a839907360b04a2f82c301be008c2a786130aaa151c315827d1c4e51ecaa281d5071955167278e411c5e37dc36d828d1c9616dcaa0863f875a05b411388910f4e18fc2c6868f0b623912aa0c845102a1284981950989e210ac9a18e38a8f7393c7208e2f1bee38b4a84947b2a4f0a2c72555098e5e1ca41458710a8f701041cc86e9262231ec644889106da542298fc7bb048d14de79985370ae238ba29bcf3329ea0e641cd8e2f1c9e18ac16482c305aa037c7208df70082159c2b685350a6e05b41138399073618acaa382c9003a39146e38e4b1c5654dc71394cb0f2220f424f84a1098213c47128e3901161d6402e94cd1c693cce14e8f330aea15cc72b8eed059e0b547508e05007e549ca4f93198f6e1e54a654f33a9ea0e641cd931f28f655040218f331bca370c07393191be618acaa382c91ba6005400e92bb0f6e1e54087815b02ce01fc6ba5319aa8251ec98f8f331b8653d4aa28de49e6753d4aa78f331e564c64aa2c0432a89555e6e58db0a63353d479580e700860e641cd8f3f0c56551c1648ead002a007495d87b70f2a043c0ad816700fe36c2799d5570d1e4c64a93804307320e6c95d87af0f6e20f43ca810f022206bca9a82c91e66184caaec4e3093d4c66021839907364aec3db87b50f2a21f432286130592037c98c9534aab31ee4442476780861d9aaabc04329ea0e6c12f95570c724aec3db87952ab206bc98081131d52056c5a0955b870e0ba2aacc63907320e6ca9a94dd0581555e02183990736549c95d87b70f2a04440d79535059255562a785470b61372e0228dcaaaa722bca5f823aaa9f553c70c555184be3802aa7c26107f235eaaa6c7b7102a4c5aa93c0df2a4d552e28d849eaa8b551495d55498aee16c2aa3c399073618ac16782c2aa8351ec6eb95411c09551630c80e72a871ebc3db87b5107a1e5443e849f021e1394322554185163ba4aa082871d69550601f94f51db60e641cd92bb0f6e1ed43ca887d26223bb431582c9002a008c98081af017154fe2db85e306e24dd2988c619262151ee98f839907361f04a8d945f0c260b44a3d8dd7046a1ed443e8eb51dda0a2c4578ee8a8f7010ca56839b0732517c166951b0c261f04a3d8df329da374aa3dc39b0732517c168951b0f8251eca9f954104c23b0258cc31d06422c62aa0c613115e0a2c1308f38aa7f098479f550f8732543aa3dc39b0732517c166951b0a8e184c2a787c128f61ca439a86451e7e1adc2d8547b87360e64a2f82cd2a36151c2a7868f02da08f4a3d553d8d3a191298fc3f7263d54ee00a801d00fd54e61649535802a008c05c531fa9ea3b6c1d98dd702da1634113839907364c7c160945f0586037c0118e050c26155401f827d10b639cc3d7883d0f5612842db85bd09e23ba47128ecea63f08d4a7a8edb0766375c0b6858d044e0e641cd87af0f6e1e54a9a8d95008a0a2c77482811ce616dc3d586132a360b2470280df003a00fc98f55359bae54d41458ee8aa6f0e642e2950eaa6b)))) (q (q (ReplayFast.packedGroup 6 0xb1c1658f850cea050c3d546758092013c7b1802f0f22532a0a1c3b3107a1d64250849f0286031c12183cb266e1fc43b840ed8ed20a74017804f0092173c2e185b30c320ecc11285730cea4aec07380ed0f5e1ed46be8d791ef63d9c97587ab10fa22bc9b293830c8e19142fb86c30e7a19ac43787f106a51da6024804f1b7619d407780e71ed119d62b98011005e012430c85c30b9e4aec3da887d0c8a191c39e82250b660ecc3d787ab107a1534250849f0a32130436083db1d0219d42618fa28ceb19d4112808526ca1d641cb85f70286031c12183cb0ed21c7a740cfad1ff602141e587589b770044017804f0092173c2e1854d0b6618641d98f631f263e047c180e70ad608a404287ad04e231e424f884710e61f7c00785410552090c175824f1efd31e626084c318f11eb62a685b307661f2496a88450eca1eb424f84c1079631e61ed8f8a8ee701240178f951d02406c2b79435107a4bac024802f009e3df40738f951d02406c2b7950b0ee6401c1128dbb1b7e004c1d992f91bfa06d40d881612aae10842e78faf010a53549b28759018e07a43c787f510b2187c63c84a0aaaf13c4271849c9d0301243b990071f2a08940278f7d01ce36ec6df83c1005e005c00983b50766170c21084f11d024bac41e84a1093a14f429a86132a16157c7f282851f5e02149c182710eb2031caab81432032216c3db8795022206d40d881e90fea187a740c0490ee6401c0278f7d01ce0f0401787910b8604440dd8fe50e1e17aa3b9c049009e3df40738dbd1b823e541e0802f0022557c80d877320323a043c88111021e06ec0b58fe51faa553e38795609d03021c11280e7076620f43ac95572a9e14d4740554f81ce36f46e0950b25763f943db870f0f2a043c0b595611fa91dce07385692a163f9404382251b7636fc1d9828510b63ebc3d787b70b7a4bac3ac879527062264088810f018e06d40d8813b03d21ddc3fa861f0f56553c2c587728c3f187c3118352aac317ac2a685c10b7e1aa4aa44e81893e13042618e80aabf01247ca802f0ade557421787af12864bb498c900eaabb15bc95d55578b32165c7cd805d1ff91f0e3c087c29287021c2da8942aaa3165c1ec554f8b7a4bac3ac87ab0486226297cd2f9276d553698084a1107a1e42aa3c3d71f15548e1ed8f70aa2306ec980550b8376540697c92baa9f7173c21053618a7a104a98cd30b081d4b76043842f0159020e1d980ed01061d62736c5b50c0a39b2207c0870b6a103a743d311037622443ca93009d0b1634a344e8187b63ff2207c42f081d380e4238797021d37fe2db92bb26c64e0a6fec843276d198639587230cc21c42688c09b013a0d9a26cc68b09b133c62a28543088e0f6400d841e8ff74aec1bc87fb0f6533be01d80351ea51f6e13b81a706c10d1e07782ab2a824aea0d9c3470a6a08d43d792eb0faa06ca1a3c2a7068e1f6c3da823298e700fc1a280e504e61f1c97587db0f5e0aac42bc5352575090696e87b083670a9c152853d001209ca06ac28d0a6e548c0218575263206cc06a8dd11b86375407292bb0f5e1edc3d987b90faa1e5443b811104820aac25686231bc9035606a85750086215c70192bb01ca1edc3ca8111021e06bc0ad83f91b96364242bc0d50aea010c0b6839b25761edc3ca8c7310ae0bb467780e50222043c0d7815b2a8e0d0435783f707f2555a677c16d05da33bc7004c73808615d495d87b70f2a035416f8c7319df0fdc1fc8e1904c635ea639c0e50222043c32e81fd0e6a12b426a839909da138c67740d58aea010c0fe87351bfe3a1c95d87b70f2a31cc32e866301aa33c41b8836d1a3a12b426a84e11a2133c66788dfe97ef13b45fb40d59d0e37fc06a8cf18222039c2568e9481ab07f41cc8735095a035474a84d506e6039c7428cf098e707f41cc87351bfa12b474a84d501ce3a046398e8589c6043a740c37106da32242868655190638a6273850a9bfb0e6c089954d02b63a149b0834090af0e641cd8baa836715d4021839907360b9ca7d81b31d0e3a641fb92bb1d2e1edc3da879510fa215c5d5c7dd18be3184289836f18d9215e5d58e8710ae0dc41b68649191214342738c8290af3a1c6ff811310ae2eb42878c7b89d2320a42bc15b07360dbc42b4bab9d0e37fc1cc8c6f18f637f40898bab0a1e13a463a4dfd9bfe07f41cc81f1020e2cc46b9c18304c6061263dc39b0222043c1b9815b10af0c6ca808648836715d402183ad02da0e641c788571c463b146b980e525761ebc3db87b90f2a20540889317035e06dc0d987dd05f237f46378c0306e6544463d80c30a1a1e3c63a886708ea1d3c2944dfd835e1f741a2950b1d01215e0b683990736215c7018e291bfa0fdc1a28e1918be0bb4aa848578c3615d4021816d0736039442b92bb0f5e1edc3da87d50f2a21f4154810f0c8a0bb40ad868f06823a6a42bc0e50c3615d40218857257553ee2ba80431ba2370c6ea8df301ca4aec30d88578f5e1edc3da87d50f2a21f4155885706e2191a98cd523051a14dca7d857500860a1c98c554d82d6044a98dc5752635551e0d783f91b96363298ccdd11b86374c0729319257553ee14695230aea010c29b82871ba2370c07294fb1be652e4aa354fb8aea010ca7d92baaa8f0b641cc839b0222043c0d7815b2a99548e14685371bae551ca91554d871a) (ReplayFast.packedGroup 6 0x5b47568e7d1d2e0d1417681b28ef31de403c49219242248c2af5547841608541088a56947328e426f8a4aaa870db45da54038be6030440488070f1620e4441940301b5548e2fd855e8edb02fc243876c888b030423985f30889542e04d84ff084154063a886b2a9f3197435c54cb832a532aa6dc20d037d532e10681c097130c7418d8b888883109c2208d22940f00fc50354b98c360aa2a59c83d093d521626194c8a8830b3c162471989ea1c643ba542f81ce52eaa0bc62b0ccd4ef601f9500a6c7089444293631131207e40f87b6a6af35fc7785337807e542a969c045012202e27d6c0e729953d0e01f810e908b147c2918f43108a2cf27a1c4dd09d62ce279ec30505853cbe2bf93b49e43085c9694e918452158c7484f0f8c32191277dc02302693b9e1b5828e9d0303dc09a4e498faa0a9a41dc2092779091e2c68055048d110e41d84429c3b03dc1634ded8ad24c8a6a7c62b01ee0b5416347ad9a9e1eb26dac04500fd281e30c8fad26011eb63d68ee7282e3a0478784251afe3c823d6c51f0a4a4cdca0b8a071bda10a421a8f0f0f5a3cf2503d4171c921c9c29187330a4214949ab8f0f095638743598f431e5e36d420393591df6130c50384eb1a89505e72484e30e661c9c3598e4902b6147c29194168ec321cc3b04e1d9c9212e40b48e1c8ebf1d7c413840ea82f52146944f439c921c9c28f85230e6614843598f432966354a7a1c51f0a46148427294da882310ac2da884110e6209c409841100020efa724ce491e863b9a9acc5230a4a1dc27a1cf4307be3bea6a7cd4f096e3b9a6a7cd4f095a4d647975405885a4c5a9f2c5230a42149420e841b0046155425453cf8a4214949ab53a58a421494211c09d0b9e108a9c5c62b058d4d662618efb1e87148c29283f907ae019c6da4e49897212dc2558e1d1e863cbc4318e48a66f122479052d5a972042a7f9c10f1f5b4e943234f7386260c54159824d0abd35fe28f8525091d353e28f8525092235fa6a0c0cb2881281e29185210a3e353c2928d411a524d5c5034f65841a36166c285289d03148429293570f5a37b421b8f3c88e3147c291852508e22bac56a846315c111c629185251d0211c423e8d1e9d03147c29185251a82119c6944e6f98f20ea26ddc74b090e4dac6c2d3c50c1d1dfe056877f0ebd35fe790851f0a4614946bf8d411aae11cc5754d7f9e42148c2928d7f08de121c5704d7f8a4614946a1847115d935e63a683a298f34f3c4034a07880e3c3a448c1210ddd21162728c9e90570eec9ac47ad8a4214943b9c5c308351dc603383d68ed311fc05482090e7e0dcca0b942e8ceb1b5c0d583668b8b0dcc1b88b548b4301c49f2424387024e2a076c3330629002e0768773001601240278f6301ce1864009801104863e4c2d088451056128424f84f1098210847c6840f098610fcaa345a18092090c7c9856b009e3d8c0738619005e224432284951f22168424f86750986165c7c545a1908e1e5ca7c4587a80a39ba121c243112201240278f6301ce186401782891f0e54443c8883d093e19d42618f8b0b2e3e4424ac5650b0d090e024804f1ec600bc3ca951105123e1a076c02f01da1dcc2b98243044a1864aa1888487971e54422810f09ca127a1e4c05d048d090e07687730ae61864024804f005e004495d87af0f6a20f443e849f0c8a1304261869b1ee253347bc40ed8ee618642b9802f009e012407392bb0f6a21f432280ed0d3e3daa076c0e70092013c30c8573005e4aec3da887d0c8a1a6c12f8f7880171dcc30c83c10092013c0178011076616cc2a680ed0486002c0738f631af635fc7b9857310ca1ebc3da92ed0f5621f432386450db61a6c34f8f791ed609647b285911ee20f6421f840f2ac23dea121c77301da1864024804f005e00441218f631ee608942b98087286a15342d983b3107a1eac3ac849f09820f2ca9142438ee603b42a686190782012401783b3048608ac1e48d851b023e340438675108e21cc41e87970fbe003c4459511021e0aa47c3816b1cc63e147c884950ad6553c7c944958b66150412282591efd0f263b98573048608ac30c88850f5e1ed441e887d0b41090e02483c9092a090caac82430ae6186442388930b43127c32284e510c5090e02483c9092a03b42a685b30c320f04017801507663e4c7c68f830b8a021c7c08675108e21143cb85a1001e54447c387710f4e1da42aa85b305960b1c1628343060a09d41218f7e8ee316fc2e08d811b0a15342b28f91021e05ac7c286a90b6119d6024801118f2127a24ac22504523e4c2e28f80879303b42aa854d009200bc00a8011092a15ac7438675079208947c68f811f063e1c217835705924bf463c8a06879315ac2d9861907661dc41e487aa8ee319d4017856b1d0e155402480150f221ebc4428f811f063e1c1ab82c705961da6087816b1f090f2601780ed0a9a18640248011076620f424f84c107b60f243ac83cb1f16138c6fe43c9810e0f247f94675805e15ac74385b30c320ecc11486750287050c3d54675810a08a4017856b1d0e15542d986190092005400887af110a3e0c7c387ad27060d0c16382cb0cea3e120a1c08504524bac9c1814304e103b62aa85b30c320124027802f002a00441d985c30b9e1da414e80ed1ec63e4c7c080e70ad608a40428e870f5a3e1c9c182710686)) (q (ReplayFast.packedGroup 6 0x289c50889e3147e19bc0cd563f8e9a0ea2b1ecd0b09ca2d8aaffc52916c5135e26b8b7a96930c741908b48938757fc19089c2ac771d3430653c5a78a182ab1cc3e3210958de1fa91a0ac6b04c417446098e9a1822b19c169219958c632b86b4ac5f195c35b4f73a7964f62679c32d2b963dca5fcd5f10422082c5874bc997f20dbc1b98bc897f333cc1b68bf8ac5b040425f562b8d82065427a47a18f421bc25e1cbc306362c4ab14c2c905cd1fdeaaf87f7033d51b6a36851499a72e2466955fda8fa35a42358d4899ef2d6c18d8cb8894f06942534bffabfa24c25e6cbff06de0dcc5e64bff97fe0db467b559bab360ba2b13cb9106363362b12c57d282d588e2169212ac4329dc56853cd83ea07ec04f92c89573085c05493cc94f301741244a7794ee29e41b88ab8a3ef176ca5051f1a3da47dc21591f09a2f1d2468b4a7786de0dcc53b561f8422081c53c561da43e1a6c911561b8b7e17aab0cc37d06cd585e2f4855e8dd7223c3755615959a11ec56256138a162a6c1908a5aa51749d494583e3201d56ce08282e4ab370df4ad94313855e0c4c1b24ab5890e11f46804aab80ba566a52ecab514ba0c8418f8aaa956b2b3c537831b15695846554837314e9583e3a48745159901ce1e88072ac1b0874298560b985a176c61b5609897e128c28a560789be312ab02c4eb09ca311a2c3c15b0b0d580e00b80250171361e0088d86ac032c1c18e8b02968b2d5418e8b44abff270c18e890a9a2f1cf468b55fd93fa0c6c4e746518ca20acc17055fb84ee027aafcd22b20be10dc9014a4b949613a449755f78e920e9266fcbd319be0dc468b4bc786de2f1aac0d5812bf257dc5c355f989d613946ab55f789ba2df2253c4a70a014d762ed935cabeb18ac16255d9abb23212af9c7470e92344aad6cb4f063a2d92660d5ad1981333e336866f199d57c610c820d04262c1aa46d54f291957be2558500aba3146cae855edabda0fdc2018fd6abdb48e4af5c3f91fc157a66a38b7aabcf166c1ea55e58bb64cc2adccd1b17aa0dc46705487ab722dc25bdd48716f50af6aa782bcabc72d8c1038bd2862f18ac18b55e1abbe578452655df89ce577aaf0c4db1475577e2708a32abbb15dcae455db97260dcc60955d9976e0db463b55d7811e023410155c1855e090c189c1f506250c5eae084be82af055cae08316abab04dc18b540789c22ce24e1c915063e270a437c12b0672061a363c32f280d066e28e819b0d8e21baae9c1ed09a91fe63fc8378aba319b4a5355cf86761974a4c55cd809604d2ae5c22d04620c42437c85310dd4fd6a4a837103264fd2ae4c5930b61548e2fe9522ab8f0adc1b2506fa49a41bc91d55c586761934a4c55c387760edc26855c184620eec31a855ea80f0acca0355bfa2be0f8c8aa50aba14e42ac21590b0ab7b12949be55bb841a29e2adcc4ed1a7135ae27484ed1ad556de36081950dde1e863d081bea34f469c1fd919cab6b055c18b539ba73614a2ad9c2c905c956c67ac909307f641d2ad7c4e909da35a2ad6c32106363352ad5c32d05d156a60fa8316901b1d3c99e880c9a97352c6b484631a75569e1fd83ef229956960219316ab4719942c155a1a582418482a842b20b1567e36e8868ab3b405c801842f1eb9566e2c883ccab3310ac1df5597808600ec83d559582ae0c5298fd31f0f5d564e552846d193953a6a7487b2879316441e4559183da14c2ac7c3ed250d563694e909d085a49eaabbc0fd2aed562e105889d86e622723e1c853100502be01d87c3015d56260ca944528cd561eac38ffb07be3fbaac3c3f907da498aac2c35705c9560e07288b0ab0335a45c684df1ab955fe024807eaafb455c81e842d22c955eeabd83ff07e23e22abdd15107f23e3aab8cf8f2ae24542abcc13f027a333aabbc359058d55d6337813d265d55ceab98f8907be3e2aab9c3ed07f24532ab3c0132acd55c61f1915caadf00cc7c4535181e604d2059c12b05d102be0598001015d4c0e9a89302aadb019caa8556b90c2220c3035069a0d210ac8325569aad2453c2179032aad310dc2159036a0df10b48375567803601faab2c06707b1558e30d80e505551de601a8778a8071214a0143478c460d1a97cc03b25f137f601d8dfc9287109c4a141298a3604a215ec55b057954f62b2953ca80b0104a024e878ad63a1a732c03f1cc951be23f946ea7f71d349fd5401842a5002aacc5932ab11db610b876caa2300fc95d5449807a5012a09c0392a2139b62b18e6c9ccf0e5c73340cb819651220cdc19b282550b610a942ca813085ca04554f82a6553a076c14b01d933be0218ceea92b0dc4a4a53e984164fa2aafc20d28554d2e10f934a914b0eb4452489984522262442c225110920363a7880c8ecf15d43b3545b810a16dc13853af89f210826a3c68b28b52bce2c985950e712b8e10d93ae87af01bc1eb446988d22b8c23684851a8d2b8e2348ae308d62bcaaacc5bf0aee157a234c483090211a457255578b360f6269bc06b040511d669b8483090211d456d4d379a6e2bcc23b8ad89a6f121423c8d36aa9f092c18a43e7aabe0f9caac83ef2aad0f9eaaf954f1fd60f9c7f6555faac65564aaf9556aac7553c7f3555faab2100492f5557aaae49c2aacc3f507f60f8c943555788020fa4930554faa9e402c1f08ff4aa9f0fcc1ee8ff89247) (q (ReplayFast.packedGroup 6 0x234cb4c86af1cca3b8ab4cce571c0a039471781fd03e20e6c1a08d732a3e52eaa8ace571c0a039406a8e2f1ae205b41cc838f0c7215cc30d88850f5e1edc3da87b325d61f543ca887d10ee0aa417682fb05f23a84469810b035e06ec0da81b11d6a09fc144838d1ce63ba436d83510b6e516cb4c864105260a443a2932e91a70354a908e571c0a0394717816d04ba365472c807711a5395e717839907363a2c72b94f30a6e517c1618edb00763814309886302b65454a57572f81be0e641cd94f305820b4476d80e71c0932e677686b50d3a32e26cdcd9b1d694f4e113805502ce4f4ab96c4472ad95cae01c81bb0161177e2b785df276d5ca61b88cdaadb70e641cd82c105aa546c77686132db55c9e1cc839b059a0b02b92c61b1dd95c8e223841eae430bb4745571f84220854535571dac2e1c42b7cc6572df1178e2db85e2ae3708a40428758ae33148c29296fca95b15cca569646ae2f11ecb5857158c321282850c043008242820d2c57f29e1040e0d28102a63f4c7c95d5713843e0612608c0bf18215c4633f84d08cb31964325855eae1f0b4c98656fd8b2e0f520d4c1a92df95b3602296ccae1b025c20f570b829a5c2610d8182a88b511437741218dde0484afb56f788aa5bdc22c57078afa17aa421d49f007e0394421570583561b5c1b2570391220e92b80c59705e15bb61dc857d2dd95bce23a85032de55bfe25c8e16adfb069401656fb867a061ab7cc751067a1adab7bc1f708a61402b7ac73108b5574eb3d867f2ba55bceb79851908ee121456b56f38a3234c423c8af0ade307dc280494392864edaa05c1ab28155bbe3dc93b6909f1ee442756ed8b86157ab75c4a31a415ba61458dc8adcf00ec43256e58a3a146404585bd08255b8e01f885aadc3013405c56df8956379ab6ec7af107a12ac24d8f30adb71a7ca57440d8a3a146420656d9895e379ab6bc28b1e755b5602296ba8937186428c851b09355b4e1308d96ada35b0cb67c8470f722212b66c09300595b2e30c85190a364edc3d7883d09355b261318ea2a777146428d8619077e4eec24d56c789563cd2b62c51d0a3216d4205440d810e1032b61c5190a36039c24e56c1851637d2b5fc2611e815af60e896bb812602e2b5cc055090a1de2b5bd2eb011209cc0cb875880f35a3c1d3821100f15ad631182a8ad67111cb5556b18e9614a2b57c6e90ad61772724c2ed046606cc3d7853d1c91203610c880cad5b0e6c3408738a9f70274a7d56ab80e25ab295bd2b7049d56fe8cd91a107de3e82ad3d6ab2b4e56fab56c5a307b15aae7c88f8907c23e2aa03c50b09da501aa57c573295d18c67db83df1f6918b6318862d0e715aa62bf92da8c4f081c1048a628c4b189c3128738a6874d0c36a85cf06cd536e1b994daad4f19f433d855ead4b12143a6876f0f1a13dab0bc5e72c2d525e10a9496ad470cdc9f656a18cfe1aca97ad2dd25ea103aa4bd49701b55a7e13086b8ad3b0c8499c569b9ca6142ab4cccd30bb90dfe1bf947eabcf0f54af396978b3e1ce2b4acaf30b61564eac9848508d62a7ab49c2152cb55a462fa8b88ad1f08541d3568d842a1d34a0183a68f9b17d414d87cd17131d145c453eba92e036296ac03f25a9034e10a93eb01a55a16b428454ad17165c2d856898c560b22b43c3d52d0b0f6c0358458ad07172c20d56818caa5402b3fc8390fa159f610f967b8eaa14c29fcc74d27f20e8a089c575285d043608980030219396611280551cb208ca7b2c74b1ec959e607380e5238559de2bf85ea99bf0dbc5fe4bc99792337a68dc74b0e82346ab3ad1ff07ee487a503c573140d59a62b593109d0f00e4743565184ee59a2b0fc5752ca1334e2e98cd29a2f1d1c68b55f3841e587aadec7452be550462fc94108d8f1a1436355958d0656f2ab0c68b2b29514e28c94528887147422143cb81ce0f2aaabc5772ac14f4623f93d0827304f409c526d8cc60ba2844c44d2aad41ee8448a39a0f610c421a842720e528c65188a39086210d482a4a39a0b610dc8ff4a31a44248142199060925f28c451c892e946349b449384e5146149b627584dd1241423e6808ce906da2f8a83dd07b085210cc936507ba0f61094847415782ae4bf2943d28724be0fac938528787ee0f7c9435673897e20ac173567187be0fdc1f892868b27164c2ff566f846a52fc324566da072109481b566ba28e40c2b34c1a72c31599e1b68ce68c131824b1f5665a78e58f6b1e8d14a78f1d2c9e3860cacc7198c1c480b2acaf595cb1f4cbb99762222b30c2af273155ae3a5956b0a5135262328d48acbf56bc5c3565d8b3611342ff4609a7961822b2dd65727b159667aa83e11eb9595e9e5963aaa0f022ca835147a28a10b48a356558ae245cab29c569256159462b6856722e1593e2b4856f0aea49eab26d16b08564582b25c6190c363ef2b24c61b0c8d591e30c864697ff0db45ff4d858e963612b22c6572a0158de87883f51ef1469e8d38fa11f560fcc7d351a7a34e1004b1b5643ac863f847eb83f31fb9590eb21840107f648d2b21d23907ea4942b00d2c9031152f604294bcabe300fc7b74cd38ada062a5fccbf919a531e63a68c7927b52ffe0c9952697872ffc5e155e384220c84b1f4cd3abe2578a5ffc3212c012e262d4860e969b2e2466983211699270e4e18bfea9b70654a6d56419392) (ReplayFast.packedGroup 6 0x152c081802d00a615ec21a842f014a449c8948cf11dd1029607383b30072089444292f9014a1eba081c57b0b02150c01c842f0956040c8ea912723ae41668ec8ee38c321a6ca574103803a037c082842109e2040c0a883db1dd23b8c8f48eed87d64742774d12d07d64492771c8850f5e20f4b8a91e11db70fac8e64ecfa3a64ebc8ed4eb58d025a8a750d3d701ad3a2e10480a9286139ce1b693da9ccb0c6cb2b4e5783260dc40e04893aa66224a724c58125b538be2bb85ea9c0b06bc0584dd7886e1d9a151c2a329ad366e3ea82270c3603943d58759048a52e26cac04b2d7935c6291944a9973510c1644c618a8e17aa239c4732cb5317e30c80e729c50d661ac82c883b733045c640dd81ce4cdc29a954c81af035c0ed80dc98030e5409e878e978b07c40fe8182977b07d41b24b558e860654a93444581824f042224ab986da4f6c0c9947895331b44ae349b188fa2ae24cfc73f23ed266624393c526d526569a280ca9287195c35c491d8d021aea0d9c56f036524664f689eb0059234e48e89190059223612995608ef7142c1908b348ed703bcb5a46c581de5504b5a461d8ad208d22eec5dd271245822eec4290866453a2b3c567086610dc9524567a4f610d4938453b8b861082299c5ad0b5e157a1cfc39f20aa416c2129058873f0e7c8ff842923f90e7e2199622871f15d42b49202854b159cb2a41b980764aeca6980aa836700ec4a141658ab2152c2f541438aae15242f540e98a860f6a041c54d0a8a16c203cc2b1061d00360ce81d6800f0e6c1c7816d1ae238bc03c80831d6a09fc1438289070e0e247398dd71dd254849db87b510fa0594776800d000e3a8412f8e631dc5001e2db93b70f5e4bac13987b310ee1ed43f687b70f021f549b28291052615bc01d8006801b05947768e2f01063ad41438dd705123ba49db87af0ade09fc73985b7007654840b6822707320e6c74594f32e5e3b6c1d986191cb2050a003c5b7069e0d4430d82ed0552003400380e90ed606cc0dc820b040e0c8a0dcc0ab042a2efa0b2c0831d6a09fc73982891dd216dc1438dd72a4238bc03c93b70f5e4bac13987b310ee1ed43f687d502da4d9414882930ade00ec1c482271ae20e3c1cd82d305ba0b647458e051d420d3c1a880e505da0aa429f861d0eb2016c0d981b502ca4b520d9c1e9101221b40d98cc527b217720d9c7430e7a0c92041c0791c5e05b41cc80831ce63bfc14182811d9e3ba46eb85b5085e15bc9db952100764f7c3db86db0dd21e04776972b016238140d7837105b60b5444697211d41020e717816d07320e6c04183451d1653cc29b8edb2a4200ec1d981b31dda353c3158e05059206ec0738015003a08cc72c87b71b2a1e5498e810a836738bc04183451d1614dc1cd839929e63b6c01d88650f6e1e54a098e0501ee01e416696db1d41020e03c8e2f07320e6c0d98e8b29e614dc76d803b01060b343628e050f6e1e54a09408387360e640d98e8b29e63b6c1d98e2f0a6e00eca90816d044e35c41c78ea104661ebc3db87b525d61e043fe826d04e60a4c14885390b760a9411f82f505e61d9404180df059218ac7768533037207a4436839f0dca0dda299c37901560dd43728215265d0a967178537007601e40b68ea104661ebc3dd83990e520e6c39a94691b2a098477182a505aa32e2152c0a106d60e640f881f9073638140eb81bb177906ce717816d054a14ec75082ed046a14cc0d9453b854a38bc36280350a751b161198e2e854b38bc0b687af0faa0a943628ea0854b0bb4724800305491b163d7877b0a661b123bdc7d525d601e49c1827301aa002416d972505551b163d787d525d601e40b6853d0b7216ec2db82ab054e00240a080e501d60bec1368e0505220b6c7768ee90516375c3da87fd00f238bc6b8816d07320e3c19c833b04ba36543bd86c506ea0ddc6718b5503721b94aba477b957e01dc5ac46c58e9a1c7c436888303d2183410896b880f338bc0b682271ae20e641c7839b1cae01e46018c5f18de266417682fb05f208fc750825f04ba547c6ca8a9918ee08d401a8215017e58fc2fa94730e9a1ebc404880103d221a42dd96b686935354151d2eb0f5e4eda03cce571c5e0a8c6eb803b00f10a8e14082871b3501e672b8e2f073201e41a28e731dfe0a0c1408ecf1dd2375c2da842f0ade4edca9093df0f6e0dc45e2407985460e6c1c7816d1ae238bc72b83491d42089c75a827f050e0a247398dd71dd20d44a9093b726ca1ebc3db82930ef61b1417d823f0eb2267c12f825d1dc636544d88603294601e2362ce2f050e375ca90816d0736265472c853b84ba3652151c39b071e05b46b88e2f1cae0d2475088d3044e003414f82a3180214ec75a827f050e0a247398dd71dd209ac2b793b70f5e1eac2c6825f1dc514ee72b80ef1db60e6c14f8c610e5e1ca41b5834506de39cc6368283096a1c421a4c2ed0466300463087af0f761f5454b8c69042a02fc2fa874d0a760aa4003819701d209240f4878f0b1e202443883492d1d14ee05f82150a761b1430e82490e3e21a4438805b1cc9234e72b8e2f02da089c6b8838f0736381406a80e52a42545477688d31d420bb4a4f8c0118c226543d787590faa016c02c8a9718d20aa410a85f50e9a1b1430e88690e3e21c4732c8010f9e1e3cb47834b0531234e72b8e051c5e))))) (q (q (q (ReplayFast.packedGroup 6 0xeec1dc940b13521b041a1836b076a215c934919f20ee4804877915302d64dd448492eb2a56237c3d78205276e508a42bc9fd134e0edc1dd84db09c60f7c1f889ad12124a14296952a8f8b215c3e250a185b20b4c3e248578ab615241da83bb05b2199c4fe86af134e215c26191c307ee478242bc6af076a0edc8de83f7239d1f161da83bb2c461f1426190a12246413c86091af007659e47d687910f2620f43da8857093d4286b1183df0f8b0ed41db83b9239646f489290c320a246c48508575280a1f147d65623876a0edc1dd91c307be4732b0fc3b5077625345068a21097e082c0ca93e9020a1b9aafdc68106211f66077834505561f649ba480fa5da203ca2455c7825612faadcc1a106c155a62ba803d2ad21edc40a9448ab6b15d4a24558582fa01faa1bc2250076021ca1b548f844a15bc2da948f2575538e01380190171537ea7194dea95715bca554bbd855e0c44187872b177955f638684beaad315d495d52d18bea25da53cc72b0e421ada501c7512c5d27e62c88a7893eb1ad448ac72b0e21237e48a89f511be143450149ed817e085c06c48df91be27b42ed89f8898b131427a48df91be27e24a2c21725a214a246fc94511be27d24b9c5f5278d237e4b985f511be085c24393c6928b55a42878944aad327b44fc897328de237a511c3b70776146c28e891f2a82288aaa6d54d149a1d2c528554d8e8a1d1c5244c01832a300243ac8752abd55060a684d2aa6702a472b49fd8cfe570a4f8c2af05c124561dd84e709d2136c4fe8915225627c2a50c371294154ae19b9450aa4311ec2ed93c6aa2b56141745513aad255f2a71c37329a1537ea6f94d0a9af1c0c37c8738a9a713b42738b3ca947196c35c53a987064ea2a3cc3152897167c34582f0a827069cafd53df841a4e6a8a7cf39086e37a2839c36f29413c4621b842d1e2140de8399037007a453a839c03b008641ca9ebc59f0cfe0bc29e2c57d0d65337e2df85c10e71055e3458156979756e466f8bcb06e633d266fc36d19bd45969e29157084a45929e2c431084e453a9e0c5452a254e263aa960ca68b31a459f831b190905460a89114a63b1cc439286baa31b03348c6530dac9e587c8ab856322a94b8e21a90448acf159c84e856725c6424a962c43125894b8e2b3843120f14b16213926aa3ef145427c84bea3b7129c28a51d5843e14c28e9d13f0d36450a070c16101c23d0a799c3451e6609ca8c6c41908b12266a8392e3113145ee3849706a257053488ac67f09a9422623d93c6a0b711fca544ee38d1656d240cd52b29a912662d18251261a093a052c437086a02948e0849909fb14b42494499814a10dc21791bf0932025c04d801b086a47040038e8f040620648de8447211241641ec84cf0a9a106c27e87390a56122240cc0a5086e20647da83ef1dc5206677180a5086e10bc8df84352382126404d8097000e3a3c1018819029a41641f591bca0b3111c1eb4819aace12660528437086a470421791bf09321074281848a893310dc21a80a5238210bc8df8ee3222a45ec82c918d010a1634113843f088e46f402e849909f24ebc2aa84af218200e440c87af095a4724442912290330ebc40c8759079a037c26084a88933029421b911522f610d48e0842f237e111c8de805d075e10fc7719059231a02142c682272386448c01d93b70f5e20643ac8e9109320f3282cd05b0b9e542c82c5115814a10dc21791bf086a4704b5991bd1dc6094c863c3ef1f6943166a384a8a0b7172c27e84209dc7029421b8435238210bc8df8ee30896123282cceff04fe0d92771c437014a471477191bd04c20fb47da4ee3814a10dc8e284352382001c747842f237e111caa8801b00de107427f82030a5a3b8a7dec09708961072771c437086a029424591c099e313f4b41441f87da46f2052c0a519e23b8c1f6841e9dc712e486494ef1ed133c61f5841f814a10d4217841f19e208a425c90c699e312e4861441f89724312114ccf1088e4b6c008801329fa0f62052c435085e02940098229083e4b6c2bd91cf23ba33c48eb441f885e10d405280130452107c01c92db0b023ef482c8cf123be3b8c8945059a0b63b8c8924fbd807241648934ecf8c3252ba20fd2db095647348ed8cf123a908a6114841f09560294009803907d63b3c2a0c61910c613b4a574229883e15ac25583af014a10bc895912701ce186426183ed013a127c7c1911510e653bc11485b70a82162c8964ecfa5ce478220fc4b707da3f0ca77810387d647a2052c4ab014a15342178ecf083e475408191cd1f7a4b12081c3ed0205107e08180a50a8a1534217841f25b600441f6905b07b2111c25b91d8a0b712dc8e8441f820605a407380a5007210bc30c8dfd20b6449c89285cf222a08a4042841ea0b715142a692db224e3ef60088edb888e0f62767c103086a476c0738eda883f0ecc02b84c3001e211c24f4103814a151425584b729d63ef400592da814b029408194eb083e12ac7de441f820612ac21784351d9e475420f844707da4732774c0a90219040e25b80e7014a10d496d800b02063b6e89481691bf9040e25b80a525b6002c1f6842f02063b6c8ec972323a13b6e0b488628207449cb919124814b10d421785810af602948ec91df23d233c477640a5886a10bc0528ecf095615ec8ea91e119e23b6a052c3b50782) (ReplayFast.packedGroup 6 0x144c51e850f0a1228cc51787410d8222a4090ca3b09d6248410d812503ae4e540fa81a10c7206144ee831911d2237c10b836f024122a64d489a68603131c18088a9129a144c51048a9898e24e4180897b1212255c45484dd12bd242602f84c712720c044bd89090db604944d19395127a28724bdc02b0042009c00c8a1109be234a484c97b043614240928a11141a4e540eb87410d8218e40d086ef13b25174450430180be131c49c830112f6260c4d189c309be24244988a55024a086c0eb81a1132227a2484c98300be131c49c830112f626a448489bd024a086c0eb88df03420dbc4cd49c3949a26b44d4c1310cba4e524d1c4e509ba24a452781250436075c0d089e313230dbc46f4983898e24e4289897b92ae137426f895f1152240a4b4c3b707720eec4b449398a1e24e4271890292d34a6c2619282927322a4270895e91530ed41dd893909931974ae344c7898e13844b443018602132421688a892d3131c06589692bbd23564748507145e0654054847d116604149ca8663134d1f9e46a8a0a898f032c26387e712d314345058a3d11ab25ec474946f146d1f9e46a84c700be143446f84e30fcd2356263805f06021324454842d143a235449ec65d13452356281850d11be06bcb0f44c781960ee41dd84c711aa28cc517820d2816141c4ee8a3d0d8652543a0837127ea1fbc08288a1272a18e437748d5898e017c26d88d491e349a4261925c91530ed41db83bb115123561da83b707720eec51f940b0a0e278c5088a4f06e20c04264842d115348dc2619230898f032c02f88a9149a28cc46f88d51492082c4c18397032a1d341d384c7017e23c2485c4e3125123564c1837306da293c4f186550ea21b3450887111492174c3a688f1117f11fc74548a98196017c10688df09b628ec4bd885706e60db451e89dd0caa1d443668a0b0e2228dc2e9886b8bea422242bc8e9281228da264c3b70776419c261906a898f14641db83bb101220040f484c9098e490a373c6e72d1d1e961c894530f49214e054876c8fcf0dcc52a8933137a1f8632e812b067a0ba23d2c80927d1131628c81e90f4a21b442984c486030edc1dc83bb247e130c92440cb876e0ee41dd84d92b86134c4fe84970cd21cac398813703ea07ec280845d13861e8418087e70fc224c45218a2b0196257c10381951cce2632065c9fd076e0eec26981fb0772570c398845d145607d439585011486125c4988669026e1e8418087e710724cec0f687230fe22934298845f143a032c4c647f18426144c50e8a5508c650aa3f0c05f076e0eec26c89fd092e134c0f689c303ea1f8427587f11206520c48447f1892e13ac1db83bb09a607ec1dc95c30e62117448f81f50e5614044928669026e1e8418087e7041a065473389068fc3017c3f095c30cd20edc1dd84d913fa125c26981ed138604dc3d083010fce07ec1dc873108ba07d43958501125228fc51387f112ae081c0ca8e6713051fc6a4189ac8fc3570c33483b7077613644fe849709a6270c09b87a106021f8c1ca81fb07721cc422e81f50e56140428687e10a1e254c4a789630a321b0439e886b0be6256a3f2c50f12991f86ae183b70776134c33484d913fa125c4e181370f420c043f381f507721cac28081fb0e621f841db83b908ba00ac01080270032234c5068a05040e065473389768fc3570c39183b70776134c0f6853108be19a426c89fd092e270c09b87a106021f943e787e10fe21f9c41c87ff0fc60e540fd873103ea1cac1db83b908ba0eec280885711521cf4a4a88bf144a321c4ef48bf8a32032c360886b0bea28a2454ca2d0196291242bc99112f225fc20392e48f430edc1dd849713fa136448589cf09d62724287850d139a236449e89c713a251bc4b4475b892e27f449884e712511c661dc83bb273e1bcc4ee940b145d1bce1058195037d0d5e36087430ddd0cde04385bd04e5017e1da83b900be0d5c0e983370de60b4438c913123b2414cab491c88e33017c1ab81d3066e1bcc16b875b06d604142ab8551025615242ad892112a21e8416883b507761c64891904f238600ec7674719876e1c641ef9051085a282a3e2c88b000652ca3d0c207076a0ee42758a330a0614345058a2f147a0654360873d0f4256dc2e9869f2b411d6e1ab805f03a60cdc37982d705a204ac01083b500321d6c1ef83ed00fe3ed23adc9fd076e0eec26c812b138646c238cc3b5076e0ee48df83df23951bce0158019026a125c4d343378ab600ac00c86f305a23a0416284e109b6142c4d683370d025262264c8510a36130c26487188de71bcc1db83b9077613841ef91cb224a473482891d10aea18649d594488de70ed41db83bb2386130c8de4497876e0eecaa0435780be4e5213ad4772929017e1b5855b005615241dc83bb0c721c3425d90a10cce26f43e282c5058e502c1ab89a90d82017c18c83371212237c3a182112e05017e4de83bb0772502c4d486c1068627f44d388bf06d60eac1db88570986131c24b8cab11aa44dc81a90a922b6446c01e816b010e1d6c2de8fad12121bcc3c881871d6a22a4975875900ea08f402f80c704e923564fe89a709860edc46a9057204a05ac08948d593fa269c46a84e312112356a95821b11aa24e4054876699570ed41db83b923f641c48a6919b24ba43a40b5803b021e32ac9ba4857937a)) (q (ReplayFast.packedGroup 6 0x181a3f5c231045e0e049cc446f9a7234942378d4a8fcf17cc2ab47e581264ffa3ecc5a10f43512c9f647478e621c9435943a38e8622441d147198e8e1c641f883df1fe91d8613f83688eb7592c7e1862320291d1e38c8fe707ca3faa38cc3ed07fe0fe492f46eb86e2322231ec20d041608245654607846208bc36b83688ab7128c89540dd837603722abc74d1cdd1546a01963e8a9301dca4b44f587de47ea279cfc907c23f4226cc3e307f64832264c5f5132a58ea221c5f50885131e3a89630898b4bb4a8344978fd61ec2239c3fb2345118e34095ce888708f414d44098d020c521ddc63d0c764c0a1dcc38905d10ede2fa92f0876b198c05943ab907a222cb23434791224fa2180c37d055e0b7a0cdc37127390486204875881971bac42f40198be611ca007c1210032136c065800f0242242c00c40cb8242006426d800f0242578406589ac801f143c007414386e62d52090c00f0a1e048200cc8df003222a4007d4e3001d00662ab85510a92156c0a18921147613ac519850d0a1e006451e4143934e003c05081430256032c2868503272a143c51d8a3d145e18e44a88749032a1b0410583732889050e06595e08193188c3ec402b8436075c013c1f50309008625d86b88033156c2a485570aa224844a884c71475003e1dd83b5004212fc015800f003203244854021801e009c0108709028505163a1949681970ed41dd84c8819304ac4d640c587fa498202fc74d0c1d00ae26d800e804f006400784db142100861da83b70776008406280cb085e066c83b4021876e0eec0648969085a426c26190868033003c00c805f0042143414e84e10a1e140c4a68a1d141a28849d089c711c605141ca86c1032a08244bb8a150bea02fc39f84c48043003c01080270032017c1da83b90a1a140c0a1802b2a25066e261907081970ed41db83b9077623c2062c43708560312064c3b5076e0eec93c84c324c500ae1dc83b5028628e428d829d11ee23fc47684e10bb61cfc0ca86c111f6233cacb93a1072e17d446c867910d221b443f88a10ffe181ca5084f50ad20d1a013c50f119500860078939001e155c1da83b7015203142868021098641c421583f7210e38bc8424021876a0edc1dd908307be41da00cc50f0a1a0064271892d120624cc483946f118d00660158021004e006427188d2818b0edc1dc83bb20fe130c845400f819627f424b800f01921f940158021004e006406288d2819303240cd424388de17ccab5419b892e00ac01080270032234c3d08207076e570c39883b90776134c0fd845d03ea1cac280839513fa28745068a05144214640ca873d0d82285447192d1018255d2064c50d092e00ac01080270032234c4fe80c5942213ac50e400f876e032cae1873107720eec26981fb08ba07d439585010f420e5409b849713fa136402f83ab076a0314aa6830108c606bc1038515019229345218a2b14a211ec9ee840710ba40dc428800e81930ee41dd8501053a13ac5138a490be6590412189ac818b032c062850d2b861c8c1db83bb09a607b4298845f0e620ee40fd845d03ea1cac28087a1072a19a42878953129e256c4b188cb0a32101c39f85f30d820304436883927cd031628680cb00be0a7406495c30e460edc1dd84d303da14c40fa83b90e56140409b87a1033603145228a4111da51bc4bf419b876e570c39883b90776134c0fd845d145228b4472946f12f10316103845f072a0312064c3b72b861cc41dc83bb09a607ec22e81f50e5614043d083950cd2125c4fe8931124a247c49687450be6066c486836506d64fdc2868932818b0ed41dc8407206e065428c83ab001e215442c88370f1e4f2406088ce801f0654115889509e61c5c07794c90886211c06280c9001d118e11583ab076a0ee44948931124a247c5118747041a0654231840727ba40dc42e88510eea13cc06280c901de1d84a644301876e570c39883b90776134c0fd845d03ea1cac28087a1072a19a424b89fd060224a44818931124a247c51187470a26118c20389330d82527443685f9120d0c061db83bb09a60c042758957135a07b40fa838729050c061db95c30e620ee41dd84d303f611740fa872b0a0227f4526895f148628ac3f88463080e217441a93c9131904864fe875b09d213b452640cb819604841808a3b2bc228f439e836b076a0ee41dd850f0a0625445058a2f0d820654474820901525624a2285d30c721a7c25f95a105ae269a180c0cb024228f41808a330a1e1f9c4a843018ab615242ab83b50aa20eec4d3865d097e04ac274892082430dac1da83b907761c3438785130a1a141c25f8951146628bc5058105041a065451c939b0e9e237a065c8df1416032c4a8812114761d241808a3d098e0dcc02f8719145e140c42b8a328e330dcc1058749053a1c64ac583190d3e56dc4d3810505bd1c660ca837304160ed41dc880910061e7c44787190382519c0728dfd228d131e1b9820b0e9213ac1908a332b16140c4048803141628bc3cf87ff111e06540e092e5085e519a180c0cb12a2143451988d514150486065895100be237c0908a3d0a1a28cc505874f11a9048614e89a706e60ed41dd865d097e0b8408283190e325094ac540cb8a26143c2848a3d145e1b044548a3d14661d042ad85490aae1544090405f8ab615242ab855100be032c263830112a2) (q (ReplayFast.packedGroup 6 0x145c1cb834f05f21bc217dc219041a250217cc74f0e9627da156c955055a09144f988ef148e02fc24294a4855b283c05488ee83330664477819913e625545078231045e02249cc89e101d6091411680a92c06410c1498a471ce611fc2a541998332077e118822f01124e640ef89d7032625220efc231045e02249cc824103be11f4a0d424193a6064c4a0419788fa1d3c9fe80a9032d077e0ef81931191077e118822f01124e6446d4199833225040ecc9f713d61d2c4d888dc83332154118822d1dc6066442b83332585066642a8231045a3b8c41b8857066656020cbc219048a25644a485f508f6596a075c0eb032e27cc4aa824511de291c9b893551ce5065e0758245045e065c46e894113ee02fc104874b26e2121c3e893530f1621fc06c889d2951065e122822f0432065c4648959017e17d49b884870fa24d4c3c5887f01b22274b1d4197848a0db40c993d510024d4c3f783550e2e0a6405f88f3106e2382075c231045e02249cc824513c2236c4f293710fa24cec9b54089848a076418c808913fe294c47e85f50e9a08540cc408983b20be404482150422231419c88d081130be43a181d9063208c411783a901121afc38b86c306c6279446d854b08fe275a044c2f90e86076418c83a901120ce40cb80eb11a1065e12285f5135d03ae41c89ae81130be43a181d906320ea440082450112065c07585f50632066641c83a881d703ac4e54197848a08c411688f311ae17d477188a910aa239c46d95d111f1022617c874303b20c641d480891012065c0cc88c511a20cec27688f883330ea44008245072e06642a596f3119a21a20ccc245017e0ea44048397125604f40f496f30a91065e12283970e3a17d4479892b017e04f40f44089900a1f8c17c81d904ba0c641228231045e077c0c6836101121c6c2fa89e511860dbc0cb819901d6272c1818293222e22f47cf40eb865a26ba044c231045e06341b081e303c220049a982f90e86076412f825d048a0e5c14d829910d2163c04482fb0cf219b433882ad01d60e941a78fb328d209043f843a5937e21544f340eb84623e1c89094690f7a03aa156c36f074a0cb44df40eb869e03ac15647f1806a08ca17dc80126a607841228299046208bc0c6836111ce276c51a87f10a950226400935303c2091414c8089053608c4117818d06c20bec45d88db06de065c1a79121117a3eca17dc231045a3b8c400935303c2091414d83970e86078c434822f031a0d8441c89cb13ca24ac17d836f00ee3eca41cc4850a951fc61b7834f1f6646e40688605209a0a2c8dd454b900e220c404878b048a08bcb1d889d28590be60ec899d06720cec48884ed13f507662a5899d107207642a58245046208b41178743074a23444d289af042a5a3c28d85f5101220049a982f9031a23541b083110fe2265a17cc24511a202fc1cb8231045a0be444881e89073152c4dc41d98a9626e4118854b045a3b8c46788d3107207643a183a5074e200446ad353046208bc0c68361048a0e5c4688993135e265c9b885f50d860d3c434889f05ea46b2469c231045a26e41d28e891cb63a7417689929073152c4dc88cf046208b4771854b074a20e410593e9101220049a982f9848a0e5c11888d1132626bc05f85f503d20a6c17c82f3235920e62a588cf074a1d0c118822d1dc609144688993135e24dcb4785f51072200446694a7132d233e2a5899c919b20049a98809072e02fc10a889f05ff0bfc0f448cb8e865a3c9f488c8918f44cc3b391ec8a9708c416f81310a9522f601a8e58874b0e9441c8373126d2156118822d10a922aeb798ebc915308c4116822f06c60d8439595a89143174c147489d8ba61566050828e8a97152c2ac822f0bd62256b01828e912304dc18748598aba08c42a58559045a154c7718857065e0cc44974857846208b4771855d0a9615642a993972bf624ba41ac6550d711fc633494a68f97169c13246f186a20be417d932e8ddb25541b689e08cef237446d836d1191154610a874d0aa1181e10a963e874b26744dc836f132d006610a8018868f1d345ff42a186de5a3a122c231068e091415089350716181c4b242a1848a0a844b5834712de261c3a68231041625941b6838905ce0b84082831910ae0e92150c231045e0e149cc424592ca263c4b786ed126a0dcc105834704621fc444e88090f3e09141738105054225ac0d586f312f90a869cf896e848b263c37689350fe20d1c4c3837d12d620d4122833912090916122832d12cd09164b7820b113a20043f7819f292a1b0c0c98803111e20243cf88050fc60dcc3a688bd04460a7c150813d10b204240e086f1116a0214a2d87cb0f9219dc3b28245060521664b7820b113a215e404879f273d20d64b7820b113a20243cf823105ca04149cf47f1868e25bc118822d06320b94095890506420c6c42b898a8ddb263c4b7883912d60dbc4c388cd0a1e50244c0434792de20d44c7834706e60dbc49a883912d50d1e4c3883512ca263c31c896f0e9a0d1c49a8839070e25ac3f886c30dda22ac4058d7904620c6409882de90af57ec4b34347906a263c31c896f068e25f442b8356868f25bc4c38835131e18e43a681ab12d61b0c1a348579156202c9f44855866a57ea41cc231045e0e0cadc483788f6506a41ac66312c91fc62ed89748c0f04c417341ab8356) (ReplayFast.packedGroup 6 0x366447ec3df11f924460ca93de92170394a5d44898a3e149420183ed07fe1eb4b8c84891de1242630c8e9084b3096473048fd91961eb4b8c8d9f07f23b32465c3f7119523e65358a6709ba29ba479c01128b123ae12d818891c3039408748dda9fe3d0a46dc2ed0ed5235e17689f8826b011c09a47618ec20e32468c3ed07ca36a2465c3eb0a46149476684030ee23662464c03b295d231628f852508d123062b9964891773b4c9d28e7691031ee498d487b846a1ed43d9887d10ee1df6323853d264d1dee3cb887a8b8b0c6c663438b8ef631f217fc7310e4a17f42fd82450d6d0a7e2e28b0506de2c1a135c2d92e1d09a609596fa848b196c326855e837f0334067811883570b2416282d30ce900a616482c5059619d200fc089003e00a447e838911a100a600f808903560e1c1c4802912c2294c4968a1e8357007c04489b90716267449b89af125a2682014c089071227fa00fc08906d60914118801f11762344479873f11ba0e1c1be88c91196236c10588051012200440186c303261f8c3cf87ef111e2ae41a9826904d652842ed85d926fe2ffc0df8639020a00e41728ec906760ce4196877d11f2231446b8d9b29150096243890a803f06ac12280bf01120dac1188029003e00941168017110226844608a13070e0df42fa873f129224644eb820927b61b0c0c98ab904d22024400880b0f164d4c3f7889f292a0bfc28d96f3057a28243b788bd1dc60a7c4e242ff8d8609141cb8231045a529c0f482ff12212206044888108fe26bc1c3837d12b227dc4f280a90e862ffa440c6db11d6220447048eb81120dac1228909135d06ae22f81ab01120dac12288eb135e284c484c38712b227dc0548743280123ae12285f50db602241b58029003e00941168017110223844a489a11232082463c93d90b4e16a44048a190f160cec3b7807504c9238612285f501120daca3785db2d262502440c089070e24220d5c45f01120dac12288e111e617d439f85db26de183447588810356223c4cf88da926308c41168333272d0bfe17f8870925f1cfc2ed905a925b1d34044836b048a11fc0549400925719fc35b492987da457a492c6c1074524863aa845903de14c248fc2092a65244633495d51389243605f88e49217085c3a5933c921309142fa808906d626e44ce89a10bb65a4a483c3df210924160548142920717d42ab49019072060a47fc06f1a6d23ee054934891ef086c9c781d691e3033c01648ef865e5142476c12b05bd198618e95f687030e0400782790cc2157a474c0b7016a1fc2473c19527721f0cac548e5890e085c9ad48938ae6224ca9e48e3841e01dc46fd3c31711166e2cd9696801f003cb0b4533801e14ca32cc00f0cb1236600796cc91ab003cb8e41a9801e06a2006c00f00190676007819c91a7003cb5348cf801e5802466c00f2799230e0078cf29153003ca46489d801e548a44ac00f2ab1045600781148233003c08c4891801e329a435c00f268d2166007935e90af003c94a4855801e4b2a41cc00f25911fc600792cc805b003c016455f801e157a3dec00f25e6173432c477f807e52c2378c231045a0cc4afd46ed846208b4197939683b3151c0ec46778e7e4f42338c21507510a863a182a086af0dcc1ab455d8e8641ca02fc5f500bd12660388498832f15740cb435981fa0d62152c5750549163e10c971e8a97024cb704079829e01e22a4c74f1a350e961c0966086ab17ec8c6431781ee5c9a181d6f31c250bf6b798ed685f75bcc6d342f9ade63c7a177d6f31cf50af6b798e3e855b5bcc6f14295ade63c8a148d6f31e090906b798f1884475bcc79341df872a55d20ecc54f062d04e61158138833300eca5e41978d0a0af2094c395025103ae33d95c48113022428980ea82830cec17040eb8112143407589f713e60504118822f01124e640ef80eb028208c41178089273227cc17d89f7048a06640cb828e833309142fa85d3278d03ae0ec814101d608c41178089273209141cb86ed0a2e0bec3a78199051e174c111893f12b225241a685f508f624dc4da8e650cd219bc48096f912b9088e122836d13ca21ac4eb4199846208bc044939902821bb412280a104460db40cc4223828208c41178089273209144ac86ed032f02840cb41d9844607644f9422383b227044ce8231045a3b8c4f784df065a4e5c48841d983b224ec42c893683bf121c33b41d9846208bc044939902820db44df8859132d06664f281978eda19da0a0c199055a05044e089cb106e27120a0c2ad046208bc04493990282274c118822f01124e644f2883713ad050615682fb0a2e03ac1228397046208b40a09179069e065c2fa829513ee4f5440481e9027a0bbc8bf89af067224aa0cbc231045a05048bc80eb06a20d3c12282ad05f6145c1cb819703b20a6c17c87d10f9e07a417e871e83b30ab417d8245017e09042e989eb211223ca0cbc231045a05048bc829f01d6091413482ad045e065c05f80c7112a08b488782230516410c01d81d911821dfa0ecc83711e5065e9ea935505350506075824504d20ab417d8291060607640ef93d5101208c48908245047e0bec28b8397044607a409e814105e646b412085d30516413412f825d007646e47d98569296a1de43d7819711821d62120c22f11290766118822f01124e644a0824103b10c0e12282910526)))) (q (q (ReplayFast.packedGroup 6 0x5b42ce4a37946e001a521c54d07b529061d8948e947f07d404f8854947b0d9c0d1896706c528d625d80d48bbb177451a9032947750fc42d4a39829a15fc1e18182818b4a1cb3883e5018928de1f883f71e3928d62ee966c94670e6410140f381e603ec25f4a2f85a6505a511ca2322ba0fb47c74a2d87fe0fc47d04a2b87ca3f62514c1692159289e41c802d01e60612512c3e507fe3fea511c3ff07ca3e2a510d069085e4afa50fc29f1629056633f8158943b2d8c2768d1492a754144a98b4916bd254e4a994f69433139c5b349d982d605bc7b349d793b2275a267c4cf0a4128560f881fd0301284e593960518a928462b8857519a645d2507c3690da22772506c09308b918b6312862d097d282e39887250d6d282636886d50a65047e08f802c940b0fe41ff91fe93ef1cac4fb49ffa40a3f4c1f1920e93fb47fc34e927493f7234c35944d78e6a07f426b49f78ba223e24f9c67d049d1c1e09083da8dfb1bf438349ef93de59641fd963893df41c483c83ef1ea527ae39593c513d31704368855e93cf35c4343855e93cb2a6c52d831b152d241e483907107d641e24f1d15107fa4552483c3f7120d27864f0914d07d645524f0c3f707be457a4d4c9a91a39270e65f89c31a29277e1098a6093bb1b542af49db82de05ac7bd49d9a17605ac7a447078e0e14824ebd0bb1e9d274e34d905e92a7254c18f8cbc93a3166c1ec49cf939e43c47bc83e321ed273e4e783fb07c23dc24e7cf6f07de43a247cc6890d0a157a2c3c58711f127363378b4a9397172c29049c9896e1ae24e3c4032125271620183eb1ea91c160b5901c8df71bec382852093870c7c5b149a782de269a4acc06f12b127067e283f923d926fe1fb91ec935b26b4350869f24b526f610d81d69373307418d8b2a936326c491c83eb246126c61ef83f7248911ceadf89b108e63e8a4d8c3e107c63eaa4d7c8d30d6926b68fc869b23e917962f2907a898f267c39584c69353331418f8b68934f05ac7b649a5ac663f124d1c23d02da1eb418689330abd26862558fde933f195c4cec7510e21266e39587210d69265e0e681c70405265615a802c8ca7194c17449938afe53aa15fc2bf0abd05fe469872682ef05fc0bb820293230674101498fa7160b0c0a7897c931b0e6415a88d10059262e41c9312930f0c742854983a9a6142a4c0c2790ba125fe01c87950f024de20edccc12b5a076a4bec409062a16542d8497b897212ac86b49798fe2134a4bbc619298125d64b1850a92df1964244496b9896343cb528d5c92d3026c04b889092cf1eb4162496581ca37f24b1c4e709c2327a4b0c1a712bf068c016495d8d6e19ec162495b89b631fa4acc4cf177124fe025817302f2234449f80b903861cca4abc09b084125562bb94f092a70c6c1908cca92a347fc0b590ec929f0e6c0a5820291d70cfc3aa821f0d02052c75a88eb0d75253620a86d32de211724a0d46727c64ee249fc01f11a2012c08a80b8927b087c49dc14d030924e62ba95a4926f0cfc0c348a9865a22a249ac93502de05a485149359f0a05ac7b148ff8ade08d2090c12111fd166e090859a8f7b04843de49338242337a496c12129ad24660908cb891fb0484b4a48d18242575a316c1210c591896090862491970484af348c582424ada45dc1212d592246090930490b3048457948458242555a3d6c12128851e4e090948081f7048407d47738242224239cc12119651cce090933e8b3b04842ce46a982421aa2393c12110b1149609092f28a47048498340f3824203ca290c1210e71080e09082028a3f064c36194448913234c35b44718242070c9a8446f824223fc1ec40038012000c0564441807600e48514121918a0482203c6052629048609083df080e1eb41fb8120880f1224292956d26ad07fe2758d0e8243122439385230e661484292812103fe4d646bf84410ee653bc25587ad0d6611bc7948ef11e0e3c6c34d84c31a5a354c2038d4488df1c9c090873303fe1224a7786b30f5a147c292847108de07fc24484ab26b204843c98f0288df1a6cafe444183fe35fc244935929de1eb422083eb1de111060ff848929de1c9c09087330d661eb428f8525088218147a3869b08de51f46a4444183fe1224a77872702421ccc35987ad26b2147c2928d4b0d363c0c7a384411e2e4f94238879389863cda0ffcd7f03fd13160dd81b884b313143d741ff918a3b620f9c5910f550486090884503fe07cc25d8184824321140ad84ad096e3b7c244817d1c663824073803f1e861e4c3da88d1096e1224422817d1c1238cc0ad84ad1dbe039c7a18791107a00fc11288bb1bb64f3c76983b30a461494ab68ecd0986521424e8e8f059e326412c8120908b147c2918b7b108a1abc46548458a3e148c5bd865d096e12b476f84890e4e147c29187330a4a211428586bb2ada3b342618b3909d2327a45dc4ad096e3b7c24485230a4a12ec70488bb11fa232c32e956d0d5e3b3475284c302d62ce247ec5230a3e2dec45dc4ad096e3b7c25d8e0901ce00e445d83b303fe07cc0ad8185021e1e443c98e330f6a08943ac825911a3216c3d64259896e1224292956d1d9a017412c48cb896e232c3d648bb810e021445d44898912246431c81ff0e4e147c29181f30e6623f46cc84b903062dec35997191afe23446cf48fd877a23f248ccdc1096e) (q (ReplayFast.packedGroup 6 0x426ea7392baa1172d9c5c883731625422684483f307ea400a844d29307f63ffa843c0d11b01420e1d683b324dd319e6418c67181a2cf464c8ca8854b0a942b9856924f941fe5f2907789da2c22833d0672c7d41ce0a684d520d71c8c835507196622d0c1b78b3298eb31d4641506b8e561cc44f35069a58e0b140a3818298230e5c60840d78152035a833d3cb0c15396672c89e2a0b7170ca8542b7856e12a2828d19d2382499c064926ea09b51bc5da5043807a40e281ec72b0e621cd44f349578b86255a341c683001d40de2168437253940d609884ad2b553a2e67f966717c123de0928e8b11ed1efe21884272465190e3df801b003a190a812c69f0d42427a7cfc50b19060c7463347398e7233b45234f579f3e3d5a7fdc8570e213ece090820308de03340164f57870e3d5a7cfc1231d153dee47c93ec9e533ca46db4f57824623da745c0b7016a20e49c64a478e723a2a1eec3dd148e3e221eec3dd07ea3e2a7a3c67f0d750c7e18f8cb489eb13d47ae83f71ea513d61fc84f3880641e226cc4f509b213ca79bcadd09da298a794cf1d1b113c9e22582029ccb116473280cf07b517366828ccd06362dda2e2c5c519fd05561af85cc80e705540394f23a46a491c21592529e3f0f747fe4f1d8b6e52aa597c2ed165d28360468a0c80e7033c0394f1bac222a6a5dfcbc3177e2c1c18f8bd689eb480c27a8fc69e33297424189c29e2f5c149a14a3f83f628fa04bc09704053c1e2858c8306422cf2782c11d038604840164f03841229aa6b5cd6b1716139c5c84af395e613a426d8b6097df39bc5f74ef1915a2dc24cad651132a0d8a32fd5352b99193e327865f0abd3b7e46880b89cef09e4b0c4ced84f2157a5e6c2e12a320ba2525ce7714963f1a094c0bf02512d760fd9114952f09fc54b4a1f97920a7c27584ca853f0a7c50f8b6906da2d72265cbcd19d9128e90b869b2435106e25184cb08353b667e6816921a9125e195849725751b6628184208b9b173436c43d5ad560f5276bc4031fcd3b4e383845c9d9b256422e4ebd8b2e11723dec22f0f793a960f881fd03113a760f7936c87af165c38343d5aac20f541eb859f06293a3e1888959061d3a2ea1c855e9d1323e41884e7b8b2e55ca2e4c5c90b9a1492324cbb90591190e0d681208a6b192429a8642823f04cc08f49d393a6418a73bc3f907be3f22737c4db09d22ce2733cbb9058d2876162933302a1286650c8a1c91cb324464988e51539399644e84549cc340f40dd90b09bfb58fc1d495bd1ad131d663a836f195933b66fe8ce306e234725f3cced1a0a0db45f347bf8f7e0f6a72dc3f1257939661fb9168856f0adc0d64d3399d234041b78d3c95ef0b2c1474abd95ee0dbc55e4ceb99d64fc46994e3f99f62d7c2728d029c6715cc9584e1398fa2ebc1b98c9695b3298c56c84df15a9382e16681d89c1349548db94b1229134de2f38d369bfb2f345eb4d1b9a364aea3dfc7bf0b35378e5b084dd16cd32fe0fa8cbe89f713ec25f41a9835214026edc7350e521aca6e0c39b1772518a4fbc73113ed36a62a193ac977303e45dc491d8eaa247235ac7350e521ad26d3c9331395106e2e3841a946757d431580fd01f228cc16144fb89f612a26cfc5c7084134ae5b98d2b09ca34ea6cdc7510d69272e32a97068b8f171c4e54d99a7825c1a64ed297085a425a54fcc9d08fe119454f4c9d954a119c64e4d918642142a37dc7270df602226bfc0f72c5935e65318b73090e2dc26b8c39b0d0224ca6a9c5431c15196635686589a97352c90183df241926be2f489ae9a970fac1fb91fa9a37010c68d4d498e2e508a6a2c751135d34fe22394fd2ac934e63aa86b29a6f17a420e4d25905612fa1aec35d14a754a4164436594a60d945b84d1b807600fc811442388463bfa687d4fb2e0a3bfa211d705084502be2b480ae883b1d4420e4d0b83e2075a679c89d08b5337e8f791f507c247b22d2c72b0e5a1692669cd3f1a060dcc5f24cc797c634f41b98d0098c315546304cc594c62b742728ad48d4f12fc28184a88cb31a9c4998658998344e4817842d226932fe0f681d6880f158c20344c988ca132264cc21119310036044800c8da31214b4845e38ade178a0d5c62b035507662aa81d8856f1b4415b412d8c6604b24a6c5fb129932e631594409967007c016459d847a1672655c51b28ad1b9e10486e6994f00cc9e94c9f876250da64cc5f51cc9037601f80dc857f068c15f4c87812a0264448435985ca0d641744c7f995a320c1b98bb498df0e1445b957c94970fb48fd4927949613b42738926969b0c8418e8b5293872d344e14c4b84ee0da260ecc8317df2cf418d8c668b8b17145b842bf81120afc1b34bb981fa080a582cb05000d0ade15b8362822f045c0c24b559906550c63a4b4b856a0d825a4c33b07192c161fc8d9095e72d8c2718d0a95732c3c2718bee86cb138c69442bf84f20afc1b246eb8dd631ba54bceff15324e4250cc4e91431084e1098b5e94ab29547ab842b1ebd295621b842d2009032e3a080cb0a51294e26d84e916d9279e4f3852094a3234cb4049fba252459c8b0911d0192452220ec8d313f61bd4290412d86b60b0a04dc09b0839046e08d812d0059293e0938117005929367f083eb1fb129265248a2b87fe28aa524cfdd07da4902523c3e922992916a7492ba8b3b) (ReplayFast.packedGroup 6 0x97c00a831909ba00a4a1c818d149204a44448cc7090a3cda094c48d02522b9c233846509ca1322094c129211627ec2718d5c9643117419681f715c739dc26e49d5841211fc05492fe803303d4341801913a9294625592fc8e6f51bc60245f3abe65082233c47f08ce35345f483731a0d137600a804f2c5113265388a6106e6295a094c4c90be604a432c954709b9196658e8b0728de2da2264c5f314da29645328a61099229a22f9c5f302d2196480545f3a2061a6c87f412996ca551c09444dd8252595c2f985f5164104a65be8b4f165204a453644a7828a0a2c2538513034a0a2414184dd092615fc64088cd197e12acb3b94eb25b6586c6a98c610b822b8c008801508b251fc1ec82c709a62924adc8e6f18e913762bf81310a260b9c96d85eb18c200542e0947f05920cc43ab8c0a8403080439b8458894f05142498c810512129c141801f0afe12aca7592db002213740d296770a2a586c6a985c10cea5bdc34183d9149113760a2857f29d612ac2f384dd0bdb097c52844dd930625d45e29072894f11d419d814509ba0a2464082e705061d5c0d296770a2a31842e08c0b094e00a226ec33b028a12ac38185e7003e15fc2e98319067213745fc8a19207a443c45681fd125a17b4b2b965e99ab0ff41ff8fe0990312e40a24c658b820e6407a8c0b1479275634189d50a15302e1cd8309126513762898bf92b0213742fa8cd52cc9115e22c84570bfa0f6a59dcca51902319459d8c9918152756928869b24a91a365e2857f0926087c4ea868d19552b8610f8bb888cb119423f84671a851196576846515c1435e25584d109a61c8cac84a9f953e00e401f9038953f42b401d902680332a7c00c50898ea64752572c0472b09118623b846108f22b921adc30906b61482828c4a508b522264448cd2a09b4134552848319514136242848115453c161cc82c09def521c27384e916e934e669c8bb69c17001c1fb83df1ded35aea7382349a732e4c5d68b0119322ea268dc3e11f6d342687690ff07f63dd267cca5914da295c9fd8a609427072478244dd942633e426e8b2a99f3284cb02960699b31bd437f88fc991717d460644dd89ba13ac59140199916324c54e801918f932ae29589330bd500de01b80411ec52fae34d864093d702d405b802c920302d405b821b022a24024cac5a125fa3952466c1f703de075a32cc69b201d131633a87db0841107e2718d2c84db0fe420f414584ba09b412f81570a1e05120abd0ef02ae0fdc1524157a1de49c41fc900a828b196419d815718c2354c32c828905060974136825f2bda02241458145059e0b6cb8396ed00a203d426584ed053e087c466414582ae354c32c845f05120a0c12e826d04be57b414584f501120c642818beb065a09442468747068627ac16682b500a234942528073132a00b44f480812826158422384732b4e273c68d81bb098a1ebc3db87b525d61e543fe9385021a0dd41bc80bf00ee05124f5c5d305ce0d8c1b084af0e5607d426a89eb180232ac666cbf309c62c4a655c0a918cf2bf41b98ace98033004585c4ed09c22c2a600c0a9176313b42708a6693d7331c83f88f106e638fa3a3c29f09da132a32cc289050609740ab826d04be57b488b80890d0614ac6a98bb10cb227ac69c87470d0228f25d8c289050609740ab826d04be57b47098c610a5a1a0c14584f50112174c128848d1e3602a4633834120d20d8c1b087db0d7e06349bb811900e6142c5d68b93176e2ea45d883910e9208546004c6788be0c641998bad17262edc2fa8cd4980302fc2fa8caa97d7140c10f812b13aa59ca5edc3990d052ae668c8bfb06e635b24fdc9e713f617cc66a8c35159e51bc5eb49fb9a120dcc5f549e799b2347462e8c9917212226663874511e2279c28e85f319aa18346168bcf158a2d7c67e8cbd111202fc1048c0093cf33e41b98bda91e334146228b7719323332136c25f04ba09b419f8335067643bc2e9831918ce13a44568b328dd72ae427484db16151a0ea6f86eb29a10a962018fea84db1a0c0ab8d5304be3184249825d05120224141828b04da0b3c16d96ed095a4ad423a89fb0466590cad887b720a22054ada908884db23c40ab825f09260974141828905160c642e984752af6590c8d395b119de0a9495d8085143235ac3d7858f115a0dbc3a1837325d6521c6fe81b904da0cdc40480bf1066525c1fc843891e30ce4341c98302ae097c12e828905161a0c092937713791a0e478850b09ce1a0a478ce132bd9232e1e78d4690db17d44364683995a2a8c654904d181918de68b87410e9635b2252c0cd11e1055e12f82890112179c2f48a5102ad0f9ea5f853482af1c2428681570672097c8a385e70bd2097414480890df21c0c38c8a370b362dec007903d1c16129431b415784be09448a385e70bd2097414480890df21c0c0ab834107ce1c0c37c85e70e3228dc2cd90d70d06232a1f3ca37011225d4aca89e682af1c0c044839b11f203b40ab90d707cd055e5bd95e9079e055a8a6c89d0919451e2868492a2671a6c29a511d97722462466c8cd0305446e0dd90ae99ab551cb2b4ccf999e335433c8d5c93cf22744f35117800e0fe41fb8db09e4f542c79351158bea4fe2887d03d09a943be1ff83f107fa3fb20e5c1cb038a080a86bc6f9125a166c2ff50bb8b2a24b2850c09f0fe1))) (q (ReplayFast.packedGroup 6 0x104c278850f0a1a14b4295879b1dbe133c32141039dda414c9d981029ddb432c8f591790f5e4bb48988fc329de4c648f491d904523bb2898d1790f5e4bb486591eb2632476411483ed23a1432e8bc87af22fe45848be89931f86015489880350506463c14590531da6432c1f691d1045247641d8915b2e3545fe8e483f723d209841fc8fc2a2f344c48bc9053007608ca8bcd17923d244c49d9931b239145e630e9130a2c309548f482531f860fbc8e88499893216826cdc6811b35456e07384ab23c9454e97b810c88e323cc030801108e20724399510fa21e40641fb8ff0a21f0fe4201927ca1df1f1c3fe8378a1af11d4249921e9d433a8430350a189aa23a604488e9197d426e5358b63164e51cc5c34e879eea3d648078e8720193fee04487510b5a16bc7fd48f991f233fa6b4cd691a2a2bd4a398c54922b1c8c48a4d0b83f2342a84ac7490d4541fe89c842b228129162b78a44a0df2b146168d031a021fac5af4d278a3614646934d6f807635bc99150698ae6426a766c1fb1d9940f6a488490a06f474c350869f22e53fe6398944b08b924261d989089fef0cf432e8a7882b322ec0ac4fab8d0e55023f5c0bf0bea1faa7c5d18725c64622188d5cb062218ac2af4f5f8b6e09ca7a3c2e50ec109d613a93e89e6f3dcc02f4213842633fc1088b70842708641094f119e2254dc6ef4d6b8ae635aa782c5730aea481a640d4cd190105fe2bb817f2a913b6e2cb8eda9e0701ec9b9462d8c5a1a9a572c06715c93bee1fc83df1ff13b4e02796a8837b082405481bc9cef39dc1f584031ff924a663789291f2139de94883ed20313506a08967f1a8139be37494ac9c6758245bd40e981d24b6a701ce631fe135c67c88169215d1fc67d58f9120063de49b19018895319fca8040f3897e03cc28489970fe212a20aac7ad02aa1482124c58d04911cb67a680a51f811c9613d828e828f1c943968710822f051c08b4d658d9a35763a987108b37166c1ed4d4d87f20fdc7c84ae7ac9a454252aca5515cd26be38489ae94231b344ce418b9422062a37dce0325f501c61168071005917ce04485f28bff17fc37d4d4382ae533438c4987930e31a269ccfa126ea3fa268cc65d2b3513fe0729336813713fc04d4d07a06e10bc9354cbb99763e8267ccf8908064552665cd8b1b7a52c46c04cbb88064682510ca2120dd326641c81190309321e4778185028e566a343c7712aca1a1c9be4c818b4209922b1c56322e215ac8b945638ad215942b1917498df100c1f58f8a98cf4aecaae8e3298cb0fac2018ff700163d525dcc20317720d72605c0e525f10da60fa838d06d208bc13b8838949b293420183ed2489277e300959e8b1f163c4ef4be98b1e2fa41078aca97f3081c7814be98b1e277c5b149cd8cda27325c1c4311ebd2d3e1078c109677425488081bb24a52c8609893fe95cf3fbc7f4842f1ea52b8e6bf896693bf085c4ef49679e0a259a4afd547160d0d861b087db12bd2b0e0bd804b02ea048c76f4ab98d1a142a55ac3d90a1529de643811894a3179c0bf495792ae134a524c145147312dc00c4341978a0d02515c4bb030d27ee51f8408935f179c38189ae88e307e4238487b8dd221ea1eec3dd2ae10d7604c835c880f10d420346378a4e18da4f4c7551e8d268e36a8e76931f18ac4c748df890a237a1ddc3ad077526361c48c6e846308c44c648e38462268a238c1eb08e121ee2b5887a8fd7121447143818fd60e023d2c20b0f49235604488d493cf17bc2f887aa937326e461a495783ea07ec850412f80263bea08ec12f023a00b2006c21d001923e655a961491e305ac0b78f74917f01d429dc23d04c9025e4ab80970a751196232850a9113325c63e836f18e11a36b0e86598d3e1a849534627842e56ea2f9c9e906cd17b64fe927089cb052c26ec8f911850afe16282bf0585132652e80a9177d129e12a956088cb30141908b1687b32eb41908b00825332141908b3e8033129c28780188053588453b8ac306da2a0200cc1450afe53ac1e184a705060a242e980190eaa00a40d2961b0bd6354c2e08d71067631943418129043e28e49bb8bc527de3b4ca4841298eaa4b6c00894eb04be5a841ed8a2b149234e4246845d017607dcaf78b3b032a04a410493f301520cbe59a8c6318fa301c64c8c9282532aa452d85f3153500a60a2857f003e179c2f64019828a15fca7583c3094e0a0c14485d304be00a428681a52c3617ac6a98c610252087c51c818326ee2f149f7870702961174834868d003104a60148341028a2944a034029828a15fc96d94eb0786129c144850d0bd631842e08029065e4ddc5714029865a129c0a2857f05120f0c96d850d034a17ac2e085d3050653acb0d8d5318c200a4281801106321374a1c81f70252117c86b845907b104a62e9812908ca41fc31384c909da332c69d8c431932340a264cb5f16ee50845b7446588ca132432c84e51ada3594a108d188cb357cc1048b12899329fc57c8a9327f62b3a232c4ed19f211945c78b1117062d9410494208253174c094907f198e334c47884ed06e62d7a094c1290992422caf98ab909cb279c39f84e517ae22fc61a44e5acae1da42fa8ba4899311942768467971e2c441b98b6488cb13b42d487450cb2182caa38cba825313242768c6714fd00a600883db16420cb424682e7053a) (q (ReplayFast.packedGroup 6 0x154e092898a88ab0cfc35c4207840e08241058a60883b3a7422e43d39ef20fcc7b743cf806a00fc7ba42018bfa11640f789052cf603340fd818308aa0f3c1e985971a8608041ff83fd20063e447bc841d1e5e3d742148364883b00fc2fe84550b2e0ffc1fe900307a60f3c6a18543087e405c2b783fd07fe10749da8f5c883b16d4213840f25ea4bb4242930e840317f422a83d3079e03346a1845903de2414b3d85a3063207ec0c1859f0b2e08042a9854d0a8610fc5f88b85256a271c5338267083a0a3c451842f0dfa1e0a451d00d08064a923c1c0872a0e228c41683430f0638145a4441d883a59da533caf315d6136c2748b7d164651cc5334aeb95e6426c2718c4715d651cc6ab4b858bfa115406683cf07a62e146a14bf1a526100c7ff4905819a17f422c81ef03f6060c05d8455079e0f4c2cb854312092e162a193b4920b2dec286850316f6143c6a193b5120a13842718b13170a2d9c3d28b90920b30045f98bf11a56354468689051abd30065d88aee97e712144e38bf31a5a13b45b64bf3980202a45f949c7938e3d622d1c0cd0bfa11542cb85a304c924b61ff83fd1fa1239614482e8819b03342fe84550b3e080449640cd8bfa116406681fb03de11541e9825d11ca36d40c28553023123962a185fd08aa11640f7825d29d641ec2cb8cc500ea02ecb3d94f911c934f675e874d0e8634f275ecd010e7e3412662ccc50bfa116406681ef08aa0f3c12e855310d62dea752cd011a760c746644e3f85d2293ca324cc58bfa11542cf8201198a24b64968d52998b17f466284550b2e3a942a194eb20f6097471f46678a1a199a71fce3f0a153a962fe845507a6116406682011b6a011435e893f04ba154c4c54e3f99262a7460386c918f933162fe845507a60f3c22c80cd0402154c6628db5008a1af419c893f131533162a194eb20f615340fd81ef0176154c26e825d0a621cec752807512a638fc6628d2b090a525a752ca4f0309388e6cf90f307f20fdc7924d9f9b3e124c23a91029b3f3a942bd92db002209847be8d9f2216388c1f690f89c47165c1ed95490cfe0064a4c4d9f9d4a15ec96d8013002242cc9d9902b1c46423c87c859707b655442d8843f0cfe1d549db85030f5e367c9768ebca11f3a9413083ed1ef93a967119109211e3df4752902b21fa124c24690cb033b007c024806701d250ec227814d043e4ba40ce8ede9d4b3a9487ed10307fa4422752d08f1efa42cc884899322164edc3d792ed1d4a432e1f590f8a177097449e508f880644227fbc093003e0114b6a806d1072265a792cf7d04c24422762d6ef10593af620790fc9d4b08a498c90fc9d271d542494e8b8aee57742d890bb1aa501b66da8dcb00c2018c4cb4069847a05b46c3806900da265a56acadd09c22b526aecb4112a6556c264422b845654726a2d5c91d7a16c2582c153061d28de7e283ed23dd1ad614380a1097214dc25d8a3704ba098417086b52d3528de7458287146e12ec3978d450516357425c83991d260ce43418b049d273a946a24e8b8a1e28da6a2c1d1050e028425c85370976197c170825f04ba445a673c72903e214c23eecec5020605b41708eb305da1f7251bc0a109720a3425d8a37092611d47924a37814212e429b8a37092611d47494a378972001c2ba804303a221943d787b5107a21f424988c1296e1b6c28a8a37095e13c434f825f2a1e3aa25f7cbef15e5336e90084ad240d31b62858c6d063a322266cc55f049a3dea5f3c57d19b1240600f8900870704941c14bc78436049419f81850707086c00f838327524e4c05b88389577007c3b988ce94071f044ae45938b921ef4226859285c70b8c285499f80763b224cec289117f0ba428546cb85be12f4170463f92c24e1a0acc7310e561c8c008801502b118264cf8a030c1218fc1b68b5f06721b2c3048a030c7e0db45af899f06d602ca365cbc717ce198c4cf463f8c12267c5e38be706d62d5c36592ef0c7e195c7fb899c8c7f18245ab836b178e2f9c4cf86cb25de0cf431f46cb978e2f9c273850d1d151b2624285a9017e5a9445f87cc8c1318244cf833b25de1b2c2758e8a8c13056c304906f14060db45e38be70c124bbc66d83211576423c303880926764dac2868ce68c132f1c5f3899f0cae0dac26386c914060db43048c2294072f1c5f3836b133e280c865850d17c1280e32b833b098e0cec31fc0890bd2179c4698a02898f3fec263460984222f1c5f3899f0cae0dac04485d30bd2179c8478d450bea169c304831b0c7e194429950cb89ce4bba4cfcc7d175e0db463846c998fa2f1c5f3836b01121b2c74586c9133e423c2e985e90bce234cb2285a713322b12365cbc70a1a2f9a364cbc717ce1b243658c7d0cae0dac044833b0a66266a835c0a104ce0a3a5e3d06b178e2f3a835c3732e51414e062956502ad3f0e83584d0947f07bc0fd818493ef28fc4fb83149ddb0bac1944e99807641a429e93e0899f15cc9b34103899e47a408183fd23bd133e08191df04c20ffc7e141038206472486591eb22f21ebc9768e9920a64c6426791d89d33040c8e490cb23d645e43d792ed0502463c74c91d908564c2ca834e9982064724267c48d088e0f7c8e841038206474411491d922f21ebc9758eed20a60134140918f26ea0d0c04590cb23d616d49da92ed1d32124c246843f089a) (ReplayFast.packedGroup 6 0x272e97587d50c363cca0f9c3af03e50f3e1e790ad00663e3a4c6c5f505350cc619884088c9f0e2414744d78bce022426b864f1d1602242f3857704be234ca4d464f8aee0f0c4c9873503fa143425584d5178a2dec00c94c289af15dc1e189931396193c4c6825f0b2e285428684d6931b272c5f347f187860ba2376c45f0a1659f4826469786761ae2171c69d05c5133643e88ae893f12dc1db8205086a133434b84b9093d1a5e21a82050d2e130c8af822922d11a5e34b822909564a3234bc4ab2541133695382292521127e87f822921ed0ede1db903a847315bc11c4205840a10ac217806b20f21bb41dbc56f076e12e481443b7876e12dc84f43b7910a195c255909880d7076401786ed040a10ac0358427009643c41db927d050e48e42b792bb0f6621dc2da96af0dd21ed443e8ee51dc222bc29a86170c2a1a5c14092f1169646821dbc20508561bb403581d9005e012c87880451fda15bc24f41d9840a10ac376806b03b249f4003856f0b6a133400f82812342022c1439239076e06bc0e881c7039a43c4399803f18e61fc495d91c502b61ebc3db862b25d61e547af810b0686037c164802d011a253a1dbc56f000e1af4047808d0fe224fc0bb90f1240600fc95d87b70f2a3eb41db47f1800e01b22c8c2d327151336102842b00d6076493e84cd097643c2266c6ed040a10ac03581d924fa15bc7f68035093f4aec3db879502d23d0c07383b7895a49da0ecc205085601ac37683b721e2127c7f681d9035e4da43db87950f890766102842b00d60edc376842724e2127c8788fed110a1ebc97580b9010202448d08f5f06861edc3ca92ed0c72001c2da84bf116203948e281d9116e53cc2669517082613c428a898d2b55133625f95350a5a1a9c76f84cd1a8d127e8788639093e186430d9277238a164496986bd2342020444287af25d63d7c1a194f3116e0cb4a6e45918202007c00381c7039a075439993930059127e44287b510fa22bc1439238876f0814215806b000e1bb41db893f00d90ede25792770c323fb401a82872aa648e2035c205084e12dc03592a70dda15bc25c84ab21fe1bc4950406b8dda15bc03584b7097212ac71192ad096e0edc80c8169285d0ede25b8f3f08e212ac0368d9f255a056ca17406b8dda127c03594eb0956151c2618f2b110a01b43d787b70f6a056c97587950fda533c086800901be03940d791e125a61af48d4808f011a3d7c0bb8343244a299c164406b840a109c376849f00d6164444287b310ee1ed443e84b9009a12dc2da8b490dd222bcb5785350c2e185427688850f6a21f429a86970f6e1e5408681af0172024457583ed1b6636bc1db87f095d73be477a8aeb23452d2e2fa936296930a1c4cbc4ab24ad1f160b4810c8b23130c376406b893e1bb4026856f276a150c255859107b6006c035806f0de23cac3e2459189564ed42a3849f009a1bb410292fd098640440b488850f5e1edc97587951162043406f80e5035e478405c82c901220d0c9ba91a8898715bc378449f8dda12e470c84c3276a151c25591050b223de44cb84c125fa4da430c87af0f6a20f443e94c9093e22bc86480df21ca0b241be82c4932f4ed42a18e19009a0f6c00d806b00de1f164cb80b88b234ed42a1819d05e1130e376856f0972089410285b5076243dc5a48f790956441430c84c30f8a1ebc3da87ab10fa164485c825729da43623e2c619050e439411d87c5115d2d2625c8b2387da43da579c2eb049d11c649f847095d70edc9b14a678d3e3bb2523c0e50c363fca376c20508564554102842722d20814217903b0dda12ac25c84b7215e3e448b98e4522de53ac07386190a860674178915f0986127c41e888b2cd24b620cec06d095655047d5819d09251bb625c8205215e10bc81d86ed22be12dc8b984ab22de18640738e45148e130424f88470f2e22c2523c04d01d201bc03589971b0d05460a892fd05891bb61e2807512510816102908d0ba6341c25c90fb040a42342e98d0722c615bc37684b7253e1bc632b8884840b1bc45238aeb252649ac53390fb02b601042b68f0b22c62bcc1ef83f92502400c35e92d30102023c8d285b725761ebc3db87b525d61e543f68f5f04e20d0c0468177242e3eb408694bb253203948eb88b729e60bac0a588ef0fb2512c19182050a5a0db479b946d0db62912579c1af22a64c6a575ca4724d63c2c1fc806d2005299e0e88a6707f2372c8014a67927e0fe48014a4794ce291a238d4651b9604c42384a6794ce06bc25b84ab03aa4a7c94c924b0dd2281c8b14a67a2c62bac80186bd29d6559c2c0815b14cd2bae0b488a714cf4a7c43186ec8de34b143788a47897243ea51ed6cf25f51bc62139163007e109c96284b7253e15ac95d86570ddb12ac94c46578f6a21f43db803f0c320f2c78744c78cae131a2fec6f10bf918fe044863e84570ecc11544718d6a11c2272c6ed09c924fe35a893e8a471ad42914a13809250ea313c7311d99068e0d18b4a834f069c625458f97d2149c2c7435d841a2fe207ec0fd06b90ade10c862681ff03fc15b49f3913a39924e3d3391bf9263e2bc898e920b012c50948a38112291a39cc0890e711e0e1cc8a3c898b15945f540f581ea131237ec42f27e1131e19d8389098d17f634088a88b471d5435d891d13e50c0619683008b3f0e5439e866f0e3d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ac569428d86760df4146422d8afa08b431596250abe1bd437f859c89ab576c60243b1979600a423f8608821703940dd810a873700fc3fd4341800e1c242bc834122f50e6632585328683586c6a985c10a4a552218bc31707da0f7c7eb4317a4620fe47ec42e3862e43741a090e50af64ed41a090e520420b8c852805521ce4edc1cc83ff21c50e6618b90dd0f5e4bb402a90e707da437c114931921c10d061a084031ed90d061a083eb21bd0d0618b90dd068253ac2a18a1305e242ec249434187fa438a18bc3f91eda0fdc13090e48627001c2e189551d1605148bd85ad1416294202ac05521ca0c4c7b6831721ca3db41f790df096e12ac00c899504c90c5e1fd90dc86270154872899307ee437202ac26100aa43741fc8f6c85c709847b6405584c23db412a90b500aa42941718e230ae6169c2e983ed21be165c12f92e72a9243340c382e900221a3c0b784cf167e53343bc87b7098221344cc84ee85c7001c1f690df0b2e552435286ab1b4d0a9e32e9634851b02243408bbd13e20c4c126865b0c9a27720c0c07b030107f61c28d6483f30e5c43641f1800e2b84a9d418380d645c20b6d17726ea4612089c07b00fa2582045c20524f5001e1a0808b02da08f4132828d01160d0400381fd07321ca40f8839b0e6a1aec25584b709aa06145bd850d29d654ec2a382c9051a044c04583410e5e0e640fc82e51e8e1a0c3ee8ec105c63a6a089c0070972022c1a094c70116001c0fe81f10e6a12ac28784d5030a2dea045c2a70116044c12e8dbc82270d042018f3e8117060c0898341011609746d880352576044c0038341097212ac3af408b84ba060c089808b07320ec42018d75062e35ec44287af25da16246db85371b4a1ad46c48eff2632368235ac16d0b1a001c4848e6a8b135aa4003431780760c5c2c48d8a8a6f00ec1cc85d30c0a10d40d98f291dfe36821d8c1830d6a540c08984030d3635ec95d86571b5653d4665418384ba36041a084031c89044e1a085691cb9022e5248113076209fc16580070306339c0278049005e00440fe87350956135449183db0452161404585370f2238546fb8e0f1c46387c30c8a408f230d040b4895f021e23743c88e411c96393c71389091c89257e07280e71d29248e00384ab009e0124026802f068224a473b8c65046615cc3afce190cae3caa1d8c007009e013400a801307320e6c1738a53051d044e00380490682044a045c007009e0124026802f068205b41138d751be637a46e18ddf1b9a37942b283b10b7a186404545598b52240a0c1c007009e01241a081fd03e21cd40c18ddb16f612ac26a453ba9122fdc5874537800e002c6d5434184be0d021d8c0e501ce3744a7a8de486830ec429b856f0682001c146853b1b8612dca8884ab1be6195c6f2453b851a14dc1d880070a76380425b84ab1d66130c754453b84c207f40f881810a7514de12f85371d620d046f7826103fa07c40c4853b800e1ca41cd8735096e12e435b8d5c8a6f097c00387290e6a0a2426b9677010612dc35b43b18682001c0fe81f107361cd41d885371b8e38f47258ed30512124c6fb850f1ae6097c71684d703762f6c71595cf177d14de22f83b104c20d0400383991b8e392c5f582891c5a135c01484b91a150ec629b82610682001c2bd816d044e0e64673825f1c56371c6c092e100aa0f0c2468df7087e54941d88e391dfe08a47138e35010a0ebc65343b18762021c3af453784c214dc2498e3c8a6f0d0422f800703fa07c439a8dc717d610d425c84ab0306135456c4341a766001a153c4b7000d0a3625c8006840f081caf9895e8227001c1cd84b91bb60d0206ac07b00fa00b2003cbab17e2001c06a86b51bd1001e0898289000e02845f88bab1c8a453c3b34113822601d429d81450519044e14682831756001c089814507ee3ab2089cbab0632547c0038bf11d8236c4722804325761ebc3ea82a70a6e531c5d58e450632022400383990736044c5a0953b2ace0b243158e3f00ce382a089d4f51e56056c2ac81131c3115661cd87c12a363cfc729861311910a9e73e831902da3a5c49182ed068a14f4153453b975614ec0b6428d97560a345f880071e7228d46eb8e44851b2eac003816d0ab214dc14680d500861ad46f48dd11bde37cc147858d0c36099c520952c8ab3001c05083990ab23bfc7888be9000e02841cc8eff1e222eac5f8952f1c8a3cfc76086e927c12fc61fb800697d31d9c7254bab97e22fcc5f4816d07320e6c5fc8a351baa14dc6e8825f1ba60b841768baa97f3312c5fc800704c24c6c3db8815114a56d46db8da1195f170c8bd4c4b84c2097c5fc80071b7a363498d87b510fa1d9c21b842d1b6e36844aa86db188f1a7c29a4c0181ca042a5fcc3f9000d2fce0038bf10aea010c13092bb0f6e20545f98be9114a001c1fc8d7497e7001c14483f91b6d2fc6130800707f236025f5d0871c792fa605086b501a92f1642c86ba8ff31ba43fc4b4b885e2d2a045c3b1011632ba5c2c42f26411fe61a287f886f713e4a7d40f3839a024c27c837b1f7a15540794b7d8b6a4c9a523c1690066291a3fcc7f92ac52d2e2da8087264e5134b954b49868a022c7af46fb81ce1bea43cc8790a692bae83a81bb24691df6374856b0ef9299e94b92a9085e425a1e9cd092c6e342420083d2942b15ac32393a71149) (ReplayFast.packedGroup 6 0x12e42b893b71bf115c624d88470f72221471b83ed07d6360ca778e4684af3bcc25c83131c2e39a40b4816b1b5a095c755423f904220743dc8873093608fc44296fe8a83146428b97111ac655042768b808837356c2ed8d56881b0f34768829b044638c4b658edd06f613e473a85410f5e4baca6a8343081a3a34a79882b1a8e111c245852b083510361118e3105360f34768840d2d963b742a087b510fa13e428c85171182176c6b0850f17ea02a45784541910a12bc703440d881a5b2c76e440d83ca111c76583e187d60fb4b698ee4879b088c14d851d081e20b43dc83cd276e38c21e6c51d081e20a4439849b105a1ee49db823e875b10dc9dd43138a3a146c55542ef8d3a3a6214dc05505363bac11182ef1b720c4c2bd8f3b1c9a5b746f6431380aa0a6ca758eea85df015414d8eeb00aa100c79d857b0062088c28c83c31c4212ac0b486fb1e610a6e02a82230ae20fdc0788f3b1e260f7c77e972d07f236e211fc4ab1c85079628e85190a365bac68f41b99cea05c6b728ed081e310b4407840c80ab0a2c111828300aa03c46e78dd9055a5ba41f0848d0f5e4bb4b7283df1bc2111c6ee40f184460a2c02a82890c2203c44558eb70ece0fe41fb83df085a364c7618eb92e5a3aea078c22305160154308803b0ae60a2414196e70f6e20540788171091a124c0a282e903720f34a248ea71c221a7c2a041b98a5a170ca85844703ae06e470381e387be38320dcc5190376140c5d94171adce1edc3ca87af25da146417782fd06065b941fc80dd0376043414882fb0482056c2e19567275d03c608296e70f6e21343d7883d0506146c28b849b02e20fe407883f707be13bc347869f15b236cc77c8ae51d5d05c62578edc81e35b9c3d7883d09361ed43f6887d0f6e2054975803b0ae65bcc0ee81e503ce0eb4a2483f907ee13b4a5894af0a6a14f40f18085270603c41b881710f3206e20f1c01f1cfe39e42bb831281e34bac01d82252de61c740f181dd03ca079c042827127060dc41b781b901b61e1c3c280f126a61d6414d823f0649184671883f707f2391c1308d828a83146c28b81bb02d613bc308810c80ab0a2428c857f29d64b6c1e184ab005e150402a8d831bf2390c3e2c1690df501562b987c500aa1bc475f47c5adce1ebc3db883d0f2a126c70b8dad03761f122a0d6e91b8a15046f3440b8ae6195a1f0d6e7263637621e6ce751da2220443242858eaa24aa131c93f1279088e1e68f4504465b0211bc48b19e214ac48c422384463bbc13183f91b7d088e11b8f15044608a4780826307da36fa11bc3cd1e8a146411b8eef1da6388c72884ab1e6a5b0c06e88411d8e209c1428c66846f0f347a2842d081a20b43dc82831ca208dc741426384460f347a283e104c63d044c9840a84c7165c249954904c64f5ca4c43e1ad7e3c041e68f4513260f847774c67adca3a0a440d3092dc90f361e68e50893b184c16443cd879a12741fc8eee903f10acb62449d879a00d42b7881f1bea50d411193b31e82147428c851b25da20f41f78f0104523c542da841300121274b63481f879a207c1f68f00903f088c28e822911023c521e6cdbf2d7e36fc1e6840b87ee3bba1e6c40b1bea00ec2b7822329de3d046338f1504523c041e682531ce10f362c5851d0a36017495d881f0799319e2058df50a3a2206762840e8817102c77784711b3e00fc2b792bb0f5e20f4b6196c688170114111801f077a102c78a80932daa4cac0798e231e6a4c6c3d7883d2d85102e28e85190b6a10ac20588811059312e2818cfc9773146467e85170a0633fa499cbb91f151e4e3c9893297f32f34341485987b6114c42c4b4ba00240548098f771eb62d2c7ef4bf7840a4a92573d16515cd2fce10a93ea97e343a41f590f08d6b007c03e807b0d692fae00f844f00ce1ad2480c90107ee3bea480c90107da0fac7f649019dae4982091c1232e1205249bb821b070e24040eb4be98a664e025f3c73f26612f6e79b8afe8e2715bc38992ba978b216c6334aed95f21384576435383260d4a5dccbb9086610dc8c54bb9a09210c4823419da076446c8a54007800e06725d5c007178903ce00380f282ef001c0bb4649800e19222c9c0070b252aee0038aba961f001c7fb4ae1800e2f9a036c00700d92b660038e8a92d3001c4b44ad3800e3f0a0bfc00702fd166e003859a8c5b001c3164ac3800e2b0a0aac00702a917fe00385fe86b7001c1ad4a77800e2ee2529c00714ed29460038a50812f001c04b4a35800e3b7a482c0071209289e0038caa8397001c0e549dd800e41ca4e8c007223926460038f2692c3001c69b4643800e190a4afc0071f65106e003841a9267001c73343d7800e0f5a3dec0070f79172600385c88b8f001c2e34923800e289a383c0070e0d246600389d088df001c2374121800e048247ec007126523460038918918b001c47e4891800e2342312c0070c4921b600388c490b3001c9744845800e22423fdc00710b11f7600388448f5b001c3d640fb800e03ea3b9c0070ee51cce00387328d53001c3544727800e1c9a292c0070a49148600385208407001c10147918806563a3bcc20d2abe4d3c72b475f8ade178e95d932d0bc51cd6107941e8e5f048c0154729802a04cc68c46ff8412082c56246b5800e086c4c8464d800e061c03e8a268b13087c4354537890a)) (q (ReplayFast.packedGroup 6 0x1a641c86bd0a1e2fac245403380d2026c0198d97003e07740228071020a09741308e311dca5b8c3d792ed0222262c35e403380d20bf4038809b007a00cc2018ee50b2e38c4064828b0b26007c7758e752aba1ebc976823702e103260b2803c80e3026c01e817b00e2229c703407182f6026c03881c901de03240bc81b9022238c46cb882d006a1ee411940ef813607249ff407182f6078c04d8071003e03bc07981c302420452079c17b00e2026c9ff80ef813600f4046808f129e1f0425a84b702223b741208e8c80e3026c03880b50193026c0488093007a12d409784bd05aa0b7476e8ed11cea3a340648eb680e300f40e784bd007a12d40f38edd05aa0b6c7468ea303c6026c02580ef0c4603cc42387df05520bb4a9a80711cbd079e32f809a839f078c04d81cf011224120f1c0f103c600f20bdc17b095a00f20bdc0f1013605ec70681e703ba08e41fb8e1a84730c0c0788e0d0b2e5cb4b808df91c2244ac021823f2a9238820f3c17b07f235f20eec0671b6905962bc968a828b007c08c40f187be01a41f0405580aa1c2c0788089112901560b28d5300a903c657086f50a49015644a85792a9201542af409b81360f7c0a2409b84ae140c0a281e70472095c29683f70136079477c80f1007a077421b83411df9079e12b850301e205140ee842d086e3c4c01e834104b507760a296f30e3a14640ee81e70e2a34c456b83f707f24efa12dc3f71e19095e249823884831f5c0794239807a08e425d8302847300f411c84ad048108e60788145007a5b0c4398813114a0a542be8709047210b4a788290847324e415e414580d2051211bc03d0af216c435786ab0d4a171c4b741d5a7ae1aea0a2c0f1007a147428c81d51dd608dc768808722f605142d98ea3082620a442583411dca1a8401e851b0a2e12ec277816b1c0d08de657803c844715f4a7841e5888e019c11b41d583aa123417e41d585fa03c401e851d097612b47038edd2d8620fc420881b104e103c76884471d960fac1f6831303aa3b920f1c4bd1d95075672f825b1b2d06e625e803c81e303c46e2817b897600f2079c62301de552a078c0f11bc201a46ec8239055903c60348dd9008200f411f8df10682078a034c4b7007901562e08524807b00f407880552dbe00f407880691b8a088cb688dc881e30154255806900aa4ecc111851901e2100c70d8f2d00661f12078c0f100aa4ecc0798f2d1b5a0faca758ef3000f150c00382f081e701a402a93b30446126c41f883d1092222c079806d02b605ec70d88631c8d05ee28d85170d3613ba079c2230c3201549d984951b6502e605c817502f62242034c4b900ab095c718806901e207946c3822304ae03cc70380551dd6147428c88850f5e1edc976879502221af46cb88b10012100c1f68ee51d963b6c76885b5082504460498091037103ce257822300aa095c7758edd0c32126c41e888b01e63adc4578e3081e7079412b80f31c0e088c76e849b1082209c13f8e752dca365476840f38446095c76e849b107a222c42387970c320154775856b01ce3c3c24a88b10d3e3b94b648d9680d3095c11180551dd615ac0f2851903a207547038eb70dd201a476e83ab25f501a612b822303ca075475b81d11c0e015477581af022239d43fc8e8d016e02d404481c7039a03c407981011da200b4b7280690242209472f8ecb10360c4a088c6e90a3a1464718803f0476281c3d787b70f6a3b74976879510fa0dec08888af1da200249b0409b87f20f7c6d98d9d088e165c04d846e84af095c078829b07f2368c1fb8db307be36742238edb0136122c296812085370fe402a8db9047e010c6c1425783ca03c4036825707ee0a6c1308f0c853724fc02a829b1c4208fc0218df885370154020823f04c23cea12bd6d5161e143c225848a83cb03c401e80551be237640f28dc5008208fc6f0823987ee37ac1fc82391aed08fe40f88232b31079601e8dc9007a0794b6c423987be5cb46ee41e5808600f402a8df1044608e424d41e387ee37aa078c22301e20bf40f182410936211c3dc84b90606221415e41e381e212ac17e40f18446015414a856b007a0ab415e804301e24c5c40b87b9047503c60f18241095e0c0c44287b70f2a03c40d783f9021a0bec0ad806c81e303c41fc82fa83c7146424d8411147a0a446ca830281e310acb6a8290807b03c41118055052a0af40f282fd007a15ac21b9317102e1ee40f18241110a12bc18141e583c612ac12041e383c60bf425c830309860af20f1c03d075903c6111829b0ad608fc01e8437277603c40f18f0903ca140c24941e58a3a146469083df088e3bca0f1c23f04460a6c2b5843701e2095c0f184af1c21078e0f28447095e078a12bc223053608fc12b86e9007a15ac21b9317102e1ee444280f11c76146428b84f91a5e143c5ef8d3107ee5bcc38e8c791771095e21b85190a2e095c27c8d350a1a34ba12bc03d0ad610dc98b88170f7222140788e3a847f08fc255840c847f10341e68223047e3c2424d88470f7212e470888851c7508fe206829b0446146c28b8229047e095c281848b082e0f04694851b0a2e141c20d43c189162534b889541124e2b4c1e0897884af146428d82571a4e354457485db015235542898bec84af08a412b851904521504aa08b6f14d2143c0548b0c84af095c24d88470f72) (q (ReplayFast.packedGroup 6 0x117c7448b41203e3d3c817848b20c2410482b904b01ca210c02b856f263e0ebcaa288bd027a06440f14571975a2e4c5db82151e6d15ae5528a9d15362a0c2ed91148acb2d2c0058f491ec23d343bf8f4a8827324c63e8f37180d0f1e12f84df078e15ec1e184130682388c96d8565005e0054a7596770106124c34794990d021ca4162856b21520fb47b1456ba962430c1f68f68882715ec96d80170aca00442cb94cd0b62157c33f8e9311f90f1e2bd92db0aca0d0400894eb07860f1c26f96770fba020c20994cd0cfe52642494413892652643408187126a005439482c504aa104c7bf8f85165e3e0a209c3ed222244945979136878f137c2b5857b25b615941a085d3002a0044a7583c3276659dc3ee81a50b66020c3478937092652643aa867f0d020bec39482c5078e104c3bf816b0915104e0b58fb0878f527c3db87950f5e4bb44218b3911ba04345a18b3f1f6e3d347dc800901ce038c39f83c703762504209456b89be15ac2bd828325b6005c2b28895068200bc00896770fba354c04185c10512124c34794b10fe2143ca4c87550d020bec3c182bf17f20fb48da456b8af60d0496d801700260f0c26f87dd09160a2424981670fe2143c2c48b0116662d0c59f8b350ed2296a2b2d14718c1150e21a83b6882353ac2a182f0863f0c7c208455394ba12140ed4541850e0b9a28ec39507220e4c65a451b967e176c5a14517939a2d4433c8b7e897b0dcca0d449ba04e43b421b9100800f126c003902f000e098445386b9206e123e14388be800f126c1308441096e12aca75848b110a158432b905d000e123a24dc4ab014209844c984410a2e53ac2c0848b093644fc25e822907d644da24dc99329d6146c28e8229093514764c992190986485228dc5610142101421784bd0de2489a28bc4b70a2d14662b78d6e8a2f53ac2a18517091615ac12982610882146489e848f05e2284c49e84928a331ae4a75856b07661864261913f206e443450b858d07d644dc1149325227210fc2da943d081d145e13089930882489c91584b7091615943789140897b450489c842f205d126ea7584ab0ac253bc247913707d644fa247c03f2576195c90583eb2449122e2209143091e48b42b4849b245e12f47ea84ab2452039c245906300da056ca5d448ba2864edc3d792ed0a2e4c64245451787d648b225ec48f080648b224dc48f245a264c2018fd4891f1104a7784ab1faa48a40b480e722862374220448ba43608a49084441897a433c28b844121b60a2424584b71c45110628b84bd219e110480f84b7091e388a220c49b21aa12f422090ce8a2f126c86a84bd219e4ecc13084b7203e428c7b5897b1c4618642b993230f5e4bb428b90db2632434c11483ed21a1145e56c868f119112f625e83f91ed512f61fb84bc89bf0a2426b449b88be126c1ff82611ed512f613090d8800f001ca75449ba1b20ff486a4441a1b2428c220885b0f5e4bb498c90d304520fac868448f850e122e31c82e90c72436435c94c487eb1a942e3803c847f08fc1fa8f1e863f2d14190831e882333dc671440d93722c6460a43cd879a10342708bdc881b0f342088bcf079a103483b441f94124e021e6c3cd179d0fa6a0a92b2879b0f345f284e907d22c221e6cbe317ca2f8453d841f079a2c2403b8485179e1d3418c9497017e2e6a20fcb9b079a2c2403b8485179e1d3405f96a5292e169c18d891d17810f361e68bce88371234b3e441189ce2f82206c40d127a04ac5d7440d97c629ec18c8607100e220c3688b9a87d32f8c1f483cdacfa0f3424643e997c20fa4433880b14f61d34b47860906d6251c4a5867317350fa653d936b17c10f361e68bae87c344ac257893c879b29ec5f18b9b2cfa117c3a6821512920f34b478f3710121e2c201876e879b087c19f811711d61d541b58609079a01d403d807d02265a9401684a50406169c35d93811a22189a1e6c21f022e061c9b9812715761f6cb2887c114f1009e0f58026878313b453643ad8aa61af21d5c6e910f25aba189c74917e50c0e18183f907ee405a181d27b08063fba17ecd4d19f10bee395867f0b350be64e2908507da3d7215ec2bd1eb20f947aa42bd87fe0fb484042ada0aa0fdc82f42a980c2117214dc29b09da107a14dcb7509c22db2060c0c10f490a565d88a6f09c62bba136c26d0c6108de11b83f907da43a2148d07f2269096e0b488428173012c05c865e84af1ed429e8762848300d4af8423fa4ea49941f48ff0847302dc028410f8ef6043a11bcf6f07be3dc20ffc21f129d07e636288fe83d358f46f184df03fd00ce01981f883cf00cc2cf41e380662d3a0efc03313bd07760198c10839f00cc99741c9806626d20e1c03325e106e601981de82f700cc3bb417180661e8a097c03303d104560198774822300cc3c740f380661c7a078c03310e103be01988688137123c2f2406380c65192038c261018900f62bc86250abd00ce01983f9007a026c6c1403d81e6026c0788071006600f428d85170aea03bc6d981111b1e05ac0b2868f2a22213c277411181de03cc04d825f1b6503ce1fb803280d3007c0ee804500d1026e078809b01e6024c69f826100660fdc17c40f384c2026c038803300820fdc786823f2dad03c607880ef1b3a00cc1fb82611df103be1fc803381e2026c01e8033114e3b2a064c6a10655) (ReplayFast.packedGroup 6 0x11435e95351b0e01fc23880810122023404781770882352c15f803f2a220fdc3d791fd23264bac2de937506860a2c902828704a647b4249918118e6098c2c68a41235e1f6424e44ef808a1a42260c66d0ad2169c02280a1114e1af46c3807f08e20244046808f02b605dc00384412a220fac1fe87af0f6e1ed490492230d1a46549758795109a21f42089375021a14d4260877909dd1abe35e8a13011a023c0bb466d808a1af46c3808d011e0ff4336869188e2001c0bb807e8cdb097490946678972110232fc28709a1195e8c389f924bd194655884811565193e2418d12888702fc10a874d2d1e3cdc40085a726a6110c132464b8bea1e143c59353110e2634307823d0f9518c66428d91167d189610a820f16c9188e4c38c848c23099c45045ffaa920a3a2f2c09729f60a3a2eec3a727b20d7a2cfcbfb06422c422ceca5d081a254c0ed8bbf10a6270a263c057098d166668084851589165667f891119f915d648084af132915c6041850d1c5d15ae34881c28acb09e41b145258a4a010c01d90748a6f0ceca7c4525a0864542229c65d2d3d018e0b98062819b033c22980cd07b5146e325889d0a49145e29b8d2308da2b6a272c38705cd135eaaa93b089a3097425c826108a312dc225c2e907bb26b435c850a87b325dc44242a980ce0aa21e7c187011200ac022898a878f05aca5d43b98ae61a7ca6084ce865f11645ae89f282ff23c476c412980863b3a08cc9690231015e8a385e90bce08fc14581290e1e022438186f90e12174c36d83c707722d049a289e50d1e26bc46984850ff6098426b817f0a6617fc19783cf0c26015c22883d8878f08fc289828b02521c3c04484b907ba26bc1e38bbf12a629742a980a92b610f762f485e70e1e022438186f90e12122446243d98bba41a464e9274878f51941acc067018904a638787030df21c241e38ad902520d6413286510b3a23521acc12906b21c3c38480890e061be4ab38e3f0ca2553c34488d482530d641e3823f0a26174c1c5961308f20f7403a850b02520f642d4843b8c161e3406b43dd86b208fc1e3838b2c2611e456c846504ca02fc11e850b0f9a04a21e3c7030df21c2450588ba80af0f74834805686b31c241ac8d9b04aa3ad21acc5e906b2179c27243598bd22b640a5870f01121c242f38f7b04a60f1c1ac850a878f124c10f818886b3422423a868c86a70adc31e8bd2847f1c0c37c823f06a615dc4624353847e1c3c38485e9228e0afca7584b90fe20bee286818713050afeb3a83f107fa480a11fc70f011226bc38186f90ff615dc38780890e12282c52841fda99a292a035c06b220d00de0218036835b010401f956e82b32d7c5bb892516dd04fe5af8b7711ce2dba02bc23f251500be5518c0d195a32a459e80bf25be1e3439a4017805e124c3aa857b04be4b6c00b85ad12de155402b857b25b6005c8a64057805e16b409f848d005e124c3aa857b25b6004412f86b705f653ac1e1818702b229e445d801712de155428780150026117c1de85a7040e1434296850303fa11741018405272206340d683590f060dac1a98057057e104a1a9c2070826279415fc57119ba02a43ce8831087507f62bd849307864b6c00b802f04be1d544b785550a1a12ac28794eb030e4ecc10380110d6e0bec53c88bb0d1e0f1c22f85a70176112c2e8827f04f21ca415f8683082615941718a3702ce27949a28b33160202a4a52413f8af600bc2d684930a1e0f1c96d8017276619543de85250cba28241c6828e827b506c5938f37170d00be249813d005e097c2bd808325b6004c1e1827d096e545209ec48d005e097c2bd85b10b2e1654aaa92db002a0f0c09e88cb09a212c4acd413d84be15ec2d88599005e0f1c9d9828f0c9e4b6c00b80130b12143c2ca95550106117c2d3813d0d7e146a09ec37d06d6081ca7592db002e00541e183530c720b4c744851d0ad607f4837813d0aea17d428b813f0b3e2f4228bc51716d21cfc0e1459f93ae04fc0548ac88aeb55e45b2456b840e15d479b856b15da0d7cabc940116e602a45884575840e10341d088051012225c3cf85750e921a8c0f1871b18f2333a2bacc4318ba2a4c5d2891f18510d4e10382e52b360a744618137027a15ac2ba93d91002201c3f788830c160d4c1e685db174d0d4e1a98c23150a1da4615457598b62e8c13a8c268ad70e441038f3715da02fc1af968f280220243c5812f0ad6064c0548ce88ad71cd4588435f8e921d0c6b6413d840e07f4837813d15da2f5467080a90326077209ec397040e17d41af8acf1592583c09e435f86be2f5c3f58b0686bf02a4a3781dd032633920fecc35150e30cc61b8c2d173230843a280a92bc904f633681c2805f124c286857b25b6005c12f801309261624017845f2c26143c78d80578ad62aa2017c57b2aaa124c333825f0af64b6c00984930a1e005c2c4850b005e13b4580402f8af64ecc1e192db0026124c287813d04be53ac2d88599078e020c1b5943303fa384c14780170b12165c2c2802f0152015c1af851b8a56231209ec4930af65554333813c83c72c2c666413d84be15eca7585b10b324ecc1e192db0026124c246850f002e162410385970b2a1614ae4955501060f1c017801508be169c2b884130152015c16282c7062a07f40fd8d4508424cd439d89d7162e2cfc28d943080af)))) (q (q (ReplayFast.packedGroup 6 0x54400e8d4285ff143c246801f04be15e4386865d0a36107c1c6403d8b8a197423683410f46131c2e4803d271259ec0f59439051e02845998b01068e2cc201ec4c70aaa0c44236808904be00f417f85ad0d4a1e8c2bc86710a1e2c045a18b330e3e2c5a338c089229a1c9a263c08907310c4601e825f0b5a095435287a30af21974263831113c9131e32e803d04aa1e8c4f285c904be15e44be95fb03ea50e44c7446d807a16b412a87a30cba0fd6352825f0af24d144be95fb062207d44c785c928710bfe2d682550d4a1aac3d1825f0af2117cb3d81ed12fa0fd49a28a6d048a11b42e38b7905fe24821fac477027d096605f867117e61c54400403d807a098412f8259096e292c502844d091900f612f8261011216b41a086a50d561e8c2bc872707ea00f426384b71382197483845c584c21e8c12f85a7170e171412c83ff0b1e2d8c4818b268b8b16b412a86a504be15e42e2897d2bf60c440fa814f0b9250e432e938a8b8b1e8c5c383410caa2e2c535858f164e0d942e247a784c609623d1c26104be28aa3ccd095113632da0d6c1ad214d16c62708ac88b273fac0b390ec84b316c400b8a4b0f4616c43cc80171f8e0d047e9856d0b2e164c7ce848d1f0a10fc2238043257609647e547a38b62005c0b28a4a8f330d047e985b1002e3f1c21587991f9516c67e685790f4616c42cb83e51f911e8e1a087a71f9a03043d147a79f9a3f4c21887a5896e3f1a3d1c3f11f8d1e763b38f848f33005c3cbd5091495002e00584ab1f9d1e3e2d794a28f0f031c097477799aa1dda3bdd271230e091c7f5457b8af65a2a015c12500551de63a88ffb13e911762ed90ef1ebd02761b983cc812b025404e845c8eef3f7420192508243048442c470785e24dcc38343e387c6346c7df43e387c60fec8e74775824a24da1e7c12504364e4c1e743698e1a28cc1b44763825e1fd203fd53b2ace007c03f88a9094a019cb7a47598c9650b224ec64b09391d2600f8123024a0e1c10d807b147e4e4c326471f817e08249f483730e3b2024221878b28a91c569a9906b05311c460cc84851e391c2e06d92cf02e11c0e5568485199111ae242846b158e299418d8aae8df7187498d949f21e11be64468952857711fcb09427d8aaa0aec13e46f58dea120c2428b868deb29b4378c48114d51b3e36786d317d11b568ba86d504c21b1412e922f095612e49578e2301ce0f1a36ac26124fe0fdc95846c58ade594a2cfc59f17a91ad64d389a48be72f3416145a586ce16942f946b38b2e55221dbc3b721391abe7a98b832681129e12f84a68d4708fc38840e9841202a407446919e461efc9268425247507fe9b98e9d03fd1a269f487c325c919b644f8c9505310eb6344801f0cda011405a825d07591a2600f868906723d5a344c50f190519b6336850f070e320a342c3870cdb04944de88cd197e1ad49bb46698bea1f3c44193710c2258ea31dc69b1ad51766a3093ec8b7b4aa494b916d0982425a2b2cc8506de31da28cc86d1e06093a277c5f51b75131e36a8980898310bc28c449d890e27b20c0c1490301089e33e8baa83e7089c0f9439192620e4222dc6d50ac90d7e3a6835e87971c34517424180860902026c04d18c90e9635c8ab887230ccc66c436181120d82117c22f14a50e2e157830e87030a1c145925886cb24bc33b887f01424d4ca13828e84273524b2d41dfab820e943448685070105662169006827f127422d8b7716be05641b78b57163e0dac09f821316e22dcc48b891b2d6219cc531415996be04fc5b88b732812298a09fca6316be085424e845b16ee2dcc09f815903be2dd41c589530b522c7c79b80bf0f9a0dac1b7836483bf2c7c5af845b16ee143c1e68373027e298c10a849d16e63cdc2d394f9166905665318b5f042a127422d8b7716e6181c404850f0f160f341b98b1f0ede100c79b413f96be127422d8b7716e60c6409f850f079a0dcc0ac81df27f62c7a0accb5f08b62ddc28783cd06e61d5418c849d16e619a438d8c790b4e1acc31c815883bf2d7c22d8b770632143c1e6837314c62dcc303880107221cfc1e581df02b3140c0ac43cb96be116c5bb850f079a0dcc5318b73042a127479b8b1e827f298c5b98b5f0c0e201c44188090f3e201444b849d08b62ddc39f891712362dd42d48b890c161c6c2f885ef0bb2140c3518b6f0c761ba43d384c1027e050c37980a70795130628783cc893b2dcc2428a6288b7116c59a84c70a1a2dd42738b7088b714346bc8b5f06323bc21b2c23d177a2d5a131c169088103064e4801729de4b9c6fd8011030e098c286850f2cf612ac25b8503079a07bcae98a0b299a116c28b817f16be2ddc5318b6f16da03045b54263939237eca7780170af6098c3558475030e05fc5b88b5f166a50643f84263896e098a197c89d04020cba131c9c929de37ec0c3892b06c9006651c801883b312dc1744019851207642bf83c30032005c28784b70a1a1fc4709844a83b3124c00cc57f051253ac1e184b700320ba40c38a9d166a324c242817e82ef15cc2b792a881d3176c5f34091adaa0984145817701d21af4048804504ba4c3490b922b2406465c0ec931b079a1ebc3d992eb10ee0a1ca9f91f481d31af4047808d1b0e53bc27780e904ba487c1f2920c81d353bc6c3804501d2284c357826321ad05de26085690b4e) (ReplayFast.packedGroup 6 0x65ca2f94f305920b448418613246a0d3437488ff1ad61ebc3d98877018e5aba0cbc15d01ee02ac83a804b037249d48a881d323fe0d0c1158e1d0c26065c05a8e8102961764449825524e108ae93a915111fe1ed443e82d1246a1ba48ff8c4724e907e634f816f0651074e0ae80ab20ea0d0c0e980f7059a09b4199945e83a743b40dc927502ba02ac1a181d324de22dca7982cb2b55074e8a888850f6a21f483a9669027506e60ae834322a215bc01e8d4f0c5649c4876803f03a647fc1678f3d0586461c17592bb0f5e1eec74281b883a745440ae83431a9e43b401e92710c5602ac83a96e30f6a1fb409d81d3035e0db40fc832305d654e20fcc15b1b96164a0e9c15d0686353c876803d24e24544b7187b70f2a0c640bdc9510219057e129859282bb02ac83a91c1068a04ee1439234818f279c0bd40ab818e49d425d81d322a216dc04280c724ea04ec8ff93b70f5e4bac13887b70f021e5401d83430ade43b40af80ab017e05748e0859101bf037c9de415d9daa0d3c600815d041e059c385415f83a6031c93a803d24e204ec8ff870d068606bc1c682d3238207e48e0815f22a107e617582ed230e3954129925f07de3faa0afc1f902bd074e05086108277031c09d927482bf12b4937413b807a49c420181b8818f0d0c8a880c721da04ec8e0815f059a517c1758305230e09747f595310f5e1eec742825f24e1057e09d91c1018e43b48a8803b068616dc2b78ed523fe4aec9b287b50f6621f443b815f246a0d3437496af0bea14d40bdc6930d321a740e1415fa3fe03dc8a882d103a60b1ca2f86130c5e057c9f6813507723faa0afc25522a247fc44992708277031c876808522a200ec1a185b70ade089415183510c364aec9b292350f5e1ee43ea815f23fe04ec841926f0f5208ac46d876b0b0a014c579918682bf074c8a8856f25761ed443e8ed505ae0e3436d84c5148a19042fa87450ad504ee06384af21d9031e8a8856f0b6e00ec04293650ce206c40da813b04ce18c491a8343018e057c0bd8965238105ee45b82cb0d3e47fa0afd151110a1ed443e8535035e454444287b50fda0d0c36d838d0efe0d0c8e0827529e60b2c175832723fd031e8a8936504ce02143188671036a06c444287b510fa1edc01d82251daa041c0ae80c7295e52c429a853f29261d943c387f4818f19c48a8856f0b6e00ec0429365036206d409d82670c6248d444287b510fa18e41a18ed5018e291446086470bea1d148e086170c2a22dc16589fd0385031e8a8936502ba19c408381b5036222143db87810f5e1f5401d8ed50dc61b740bd80bf018e267cb8d85db11e905760af815d23fe06e612e8fea82f705ec09787e30fea5254a5c81b90526522a09dd151110a1ed443e87af107a1ee43db82251daa420c937861910c6039c97d8f0f0f521d94b2386c10e7a19ac2fb813b018e073a352c8631e1e164c13085ec8ce345441a1888504ce18c491a803b0f6e1e54980926f0ce222dc60591c08ce304148a892f9021a03944a882cb238118c605085d31dcd1176042845d1031172659f802b176d171e0428aa728b50aee15d86308b8b3c1c3188ab508ca214cb09451b98ee4fc465244d7871a1a0c4d844c79a96098452543478892123217fc4c705fe10b41a344c7847e2552117c22f20aa0bfe1fc8f4e845f08bc216843705fe08fc4aa834787f23f2a17fca31258254244ff422f845e28c43cb92c0845f00f49038fc7006208fc2bb8ad905120a0ca7885eb2c362704660919314960e7c2d98f052576124c24687af0a5a289c295844f25d6272c3409383235e0d0c4e8417382e60e240be82610d7214342498475157105ce17f807b02e605e40238125146a08bc14742ff82fa098435c807b008e049414482830c7e04ac28589ad2bb2182423b9147074900be6548c8b005d09b60e895cc846f0d9c46841659d0e4022044c74d017e1d6201ec237007a15e4041808902ca0bfc263803d0b4e09b40b784e309da25ac577426d807a1e8c26384d71682198c1a3850f177e146c845826d063a0dcc5a9451b807a08dc13081650a35135e1a3850f007a08dc3d1826102ca095412f850d09ae2ef43a3851b896e0c5a263c261007a059412f84b714950d1e01e8579010608dc04487a302ca0d1a11bc4bb096e08da136cb6709c22d8211bc03d0af20f2c130816504be55cc525823704da05ac421446d825e1f444c6446b8bb626621fac9d702fe10d44ed424584c2091425b871887330ffc1f69208868f2dec17fc4ad15a509160b2803d89761974130803d05fe091435286ab0f460d1c2e383f507324d121fac6ab0d4a171c2aa801f048a117c2d6825504be15e4253897d13e607b4a4884688733117c1cc846b0bf624821ccc48118390d1e00f8398848b19741224311870e0a3a17fc25f0f4d091601e82610976195400f825f0af205fc24684930a36143c504838d0d061ad20a8c45b0d0500f601e81510cba09143d185a71b7617d458b42458cba1e8c52d41518d4a1e8c12f815129362e3a0a8c03d0e821e8c5b2803d0a4e1bd4536801f0b5a09541a08b29017e506c456894506d6028414783f50b92091201ec25f0f4600f40a8836b04c22e1c5b18a6b0dea110c59341518b5a0954130825f0af20bfc9c4967b003e07ac0f6870d12fa09fc32e838d141e4decafa9333096e)) (q (ReplayFast.packedGroup 6 0x10e42289239070210dc836820501260fe47f0806913610e06228923907360c6492c845b070241b4216924b0b8645ec225445b877211461cd831908a110e621c84d11cb6494221cccd524a10ee61dc9238885312e417143e782d20b8a1eec2e107b90e6e25c9239073657aa1ecc25d23e90e6e2689239077211c4268923920da0e6c219842d24a2492c27e848d0b86018c4c843b98ece452a1cdd06d229649646eb84b924710e1603e821f00f6248a138c67528fe145211dc23b04e21ed429e84cc86eb0dd41c2826107ee424a1c2cf5907f20dd21bcc6e92cdd0dd6043902706ea425c81c888508164244255907486eb12dc83a432f8ea61a8a193c215017e1c741d342fb82565c4a0e7c6c1032a03c605f80f1039e1f4c179889e85771e447fa83eb201509160548906848715a451d40198032143423a41a58ca2120c2428cd080332924b54804f0092061c00c81a51392090c25b817a84870aec49641a5851215fcb54961b009e11d40d2845f149209142b882e91242564a0a8c50f08e902ae0558151149212dc1728993106a0bea0a8c4df0157292425b82e50afe174c0d2801f132612ac630818702a202ac82683a502fe169c56c8b3f14b62cf4197821704862cda055c1511492264c00c9677095612dc2878289030e0b9422d868301561ad423b8b3e82a32924b3b84b705ca005c249850f05120544225430586f20dd4182912d0aee2924141828905164484170902d29e217ac193912708b610a4341912906f7143c2494379860a00f48964375860a44b401e8305225a0dd400f85771492179c249875309122b621bad12914920dd438782e120990dd6182912d14922b64b3e8056864f2224adc8e12860b0fdc891899308063e0a177c01f0046007464c42ed8ae60f62161c5730d890a4e19f84b905250a96acd89668527061c13089c884fb4ecc4e4412f832604ba138c6e9148909beab08af71dc509b63b3800084570e145084213aa1224020e9cf730c1506e62d394f8836f0dcc10941978b4e14da0bdca4911c9057e18d8c1e82bb16b435c413ba9ca45d207dc0fb0d4d037600b822e818f2474340803d293102be102958c81573f748a491f324aa493c30c83b8810f12e400040658b6e272a016c68d091d002613e8ced058d000e3418e08800300240018001233a0a04002907b06f649bc292827f246a49cc8a884bb1cde49d2004c00300024674140800520f60dec93794fb09e209fc8a89075246a03748764003800a49cc8a88001233a0a0483a93b70f6e1e043d7883d04fe0024938802d24ce53ec68784f1010e02bc001806527c20dec29e84a124dd021e000919d050209fc01692671dfe0d0c043800924e20014939915120ea4edc3d988770bc2180c30080c715d643b491a87b50ffa1ebc3dd8377027647fc12c825d015504ee000919d050241d40029273001249c48a882ef097649d2063c00524e64544000919d050241d49db87b50ffa09fc1bc9234815709443bd40878002467413f802d24ce343ca7d80650a120f32032c001233a09fc91a800524e61ba493a86db050206bc57590ed05aa384a016c00524e64544000919d050241d49db87b310ee1edc3c0827f246a16d404393272e5649d425d90ec801309848a8824524ea3fac00292730002467413f93690f6a21f412f91ff0d3e49d493992350dd214d2002c00105064672000c00124e600141449234800b00049398a4922a2001493a80090db600b493885ed07ce1872016c009000a00b436d927522a209847f583e7099d00b600092730d1e2b62004c00124e6002414590748013454400292750ae600049398a4923fe3b5401d80852dce1ebc3db87b50f624bac3c0887d0fda1d74004938326ea4e1429c853d0b7216ec01692710bda19042d5873f03921834443887f10664d4c21c80b11d920dcc44f82f5064900b68a8800524ea5b9c3d792eb00124dd4933800112aa49ca004d151000a49d40009273149247fc1a291c100121a3c2f68d532a9100261a196e70f6a1fb443e836b149231842f982eb064a0dbc29a4005800249cc8a8800520ea0024384803d24e218743d792eb066e088c9334009800a454401e92710c3a1edc3ca836b06860d148e08d4f21da2bac876800124e629240bd400580020a2c9394001a2a202ac002802d246a00240009275007a49c430e87af25d64dd46ca9266800316dc2b786e900ca4bac139800101024aec3da87fd06f206bc9ff40658f5e23fa004c0ab22a215bc004402d815645442b78287001341d42928dfe800b02ac2db91510ade43b401f8005005a47fc2c992bb0f5e4bac1398009297500b6876802d24e20014152402d863202ac2db91510ade169c1229275110a1ebc3da87b325d61ff443b94d504de41d414392350dd25abc1cd83770bea06dc2ab400584ba4544876803f015616dc2b791ff25761ebc97594d504e64dd483a800500120204933802d007a49c409d8065035e5b52032d15121da00fc95d87b50ffa1ebc3dd92d506ea057c18d8249230d00b600f804522a243b401f92bb0f5e1f543dd9275032e558c93791c10c6a0404016806700ca195c175959b266502ae8a8856f068602ac83a815d0372074c063819724de537445b4197a2a249d487688850f6a21f435291fe818f06e493a915103a647fc0ae83430b6e15bc1128ed501ee) (q (ReplayFast.packedGroup 6 0x29240018c611b32015448e40978006046c04b80f9058a153c524811d043e146208dc0030236047604b80f9058a57d43198a490c5e52645a08a4918c20a24197411b812e03e4162862f0a8e15542a795f505824ccc52485ab0006526410f95490e0e0994089854705060a242d240f981f2095400180f9003a025c52485a3002a5aa400e950d045a35fa07cc0152d5203dc52480f9019a19046bf40cd9492000cb89953a812f292400180cd123a025c0998135023a093408d80190afe0e94b0d852f11c5046e00180cd0266046c2968156826b18aca35822d0a9a003a099c0031492033448e81330c561434a354133800614340998a490006025c185823d019a2474630813514920a24145899d089605cc7098f1b09aa18a405480bf0f9a2eda09ac79305120a2c46641338006046c04b80cd1da615d208dc253012f000c52480cd2ac2046c08e8c610266025c391831527da054c07c826528ca264c3534133823a31845248003019a07ac0f681ef062a1cac13281f1058e0a0c1448366812f292400180cd04ca292408e8c61023655840018993012e03e403186a6812f264c0018531091a292408d9561062a143c2818d7f1a4a025c09a81bf1ff1047628680028237000c52480cd123a18ac384946a819b29240638ad8800b292400283a52ce2019c3004057889e0332017ca49047d000e524811b023a015c23a828b18c20a0c1448493000a0dd41aa868f14f21ae42d3857704c253c409980030c2251fc2c7802f0a92174c284852910ba218442888830c16324c216851a8007149413891db058e000a099c057023629241aa86b90aee53c412a828914f20a0c630828b02f6050409985d904e217ca1aac05709260a246a9828b050617fc08e815700ae292423a84931aa60a2c14482830bfe046c1d2817b023a0d64095946480af124c02b4173a04a274a02bc11b1492179c2f480570ea2122202bcad9023a055c23a8a4902360a241d282e902e6015a08ec4930afe006408d8a490ba6264c14487f10786061c0bf83a5167a2cfc52d85a71331046e384811d092615f4141803d14920a2c6a9961b0bd653c46cc82890b8212b425d82df06aa1cbc08d8cbf09a62dea1aac51523b65bdc28081ab004e0f54af4411d896e15f401e8a49263a124c2c994f11aa60a2c144811d018a4c74b43867f2d0e414c22c81fb28d90476a7885eb1aa6292498e80c520a65a1c22c835507a20474466411bad0e046cab296ab08a1046e22c835507a2046c466464d916607844a2464787364512320c03d04c909f654c89a309a100b612e82610c72041413e802c8c630a1c1ba44338c9e2b32088c397017e04421c0c3810d5e10d47f743818d5e10cc9a0425987ee0e02120c21514f906b62fa8258806f00dc12081ac8c5311e423b8aa48c3b123423080008c33081480b83ed251d0e1601f85e2803f007c1c24009803e002206ac01f01a9185e00f86ce883f007c20f4489803e122208cc01f0231185600f89ea8c23007c47b460d803e193208dc01f0235162600f85888227007c0894601803e38fa2fbc01f149d17b600f89f6823b007c08e45d9803e27ea26ec01f09b906a600f81a88b77007c4ab45b9803e4142252c01f094916ae00f89dc8b27007c4b0411f803e047a2c8c01f12bd06fe00f81be801f007c0074533803e14ca2c2c01f11b115c600f96ec8ad7007c4694569803e233a2afc01f115114fe00f889c8a73007c3b94535803e21aa282c01f10ad13c600f885489bf007c41c44d1803e157a267c3e51ee113363028542898b082c2ee44a185b24f02247d60b186504be1c9812e887f123c142443197e20f7c1fb90f68853007c2a6855507b6124c67943c789a226c2121c069084a13441e3843f05c610c4314806909a215a401f8429094247b4350816b2dc6125c3d787b70f6a4bac3ca87ed06520bac12991830b1a51ec12183fd23660404164834305160a0c8329199270a4fec08644a187ee01a2218c06909a22924214c3f724750f1e212825d084a13440348429086201a417184d101ce0f1c21fc3f722890f1e2b483c68863109426889bf00d110a61fb9236884b131403484a11fae10947f18a490afe3f147c383c30ad20b8c22583c70962039c7ef4425884a12847eb84c51f0e12e425b848d05c63f944428a4d0f5e4bb42148f51084a10fc22384308853131403484a11fae229c7f2869b08523e1c17689a0898b109425080171fad12862628f51077a3e1c21283170ece10b425044c59f0e0a2c7f183bd084a0c5c3b3842b094354247ed4431881e3f6a212cf8709423f5c7ee84251fc610c4266442589423f5c3bb8fdd098a13342128fdb12aa38942828474899b12843b38fd6898b12847eb8fdd1ea210cc3b344a18eee00f47f284b905c6221420589a087c70f8c8e290c72379123e01e89e888e3195411541438416050c3448373085e508222dca4900ad1146524826488734b7421785b5289d0f663b3913e87730744048439b89a23e1c1ff84032292005c034c06923ea292492c83b9073648e46eb914a87370e6c21c82e2877301a48fa8a4924b241b41dc8d9505c60f64228925b0956495c261914a88a312dc1ecd5ed00d20f621dcc3b9247210a41dc92390873452c2688fe102d212dc92d8863132d0ee68a5806923ea292492c8381840a1d9a034c4510772) (ReplayFast.packedGroup 6 0x6cc251417588ea098425b90370a1e02420a4c00b00320524130817507fa485a0bac00b00320124130817503120ff472485430d7234ea0c4c261099a03042428adc82eb002c1308241096e1ae4a3a414984c205241fe913e8293109c13083fd0366417c25b922d10f6197a090c261024212dc9114121a43e44ec34d84ab243a0bb43334019801609844c9922b000e0ff49104007801612e4003400b82423f1c00c8fd32d520a2c0058f4e80333e140908fc700323d3c0c48fd10ade12dc7ea869b050e0de4212401983123f4400c8fcd276e1ebc976814926323f2a005c1750015062600c8fcd0242005c7e3417582421e920a4c1211f8e00647e6822907d63f2200cc1211f8e12dc0908fc7097211047ea81211f8e00647e98f850956130c7e7412182423f4c7c2876707ee3f4414582fe824304847e5842b0f3904861de83f10f2e3f3205cc14b2e25020e04c80210292020c05c84b91492097c05740b9958602e2041c099043e05d4b3e84b90e32055c2cb80832a1604820bac02102ea026425c81ed043e062410983470d5106261098083031107b610f87210b9606248ea41cf8bf617420c4d50b13225c3410141498256140c2868149020a143c1e68a9d1926142c6478745032a070c70986e682930cfc010c17d025602649a5821f0a1e06249b981ff029206fc2868021002e07b43aa82c7299a00f453c8e13039d07b6a66850b18c607f418e81c2804306fc04c812b2696008464684e10a1506fe10f8099037e06240a4817d091a12ec0a294990d7219ec31384190a6506fe25c850d043e02640c48149025607fc9a58c81037d02be0f680ae837f003c0fe95870c46176c636417d81324d2c10f8189029212e46a14099897202644228261095e06fc343848d018902660be81f7003e0264089893f0a1e04ac007828f0a1a0e320e7c761062d070e0e78d030386138467d41cf845a0e4c19f8755039e0e562d6867d0d75073e616822d072634042fa8ac5078e34f40e18cfb11d632f433c83950a1e0f3437f8293067e087c6828707098e073c6254393838633ec271813e838708b456281c3072623ac1e38335027e34f46168d010b3227a405f82610c961cd21c9c1c30d162b14681906f01da166411e8c2d017e1f3468041c39a0216640e1850d0459070e0e1867f045a573c05e41c3845a340c6258cbd0cde34f46828c2d0bea0e5436085a9038508b66168cff045a13a409f418f817e063a116c39300ea08b21c9cd01158a243467f418f8326063c336422d99fe34043a588f9158a139c26d8d0319f60f1c3ba893704d2156c1e681051c26165205ecc85153602f423f8c7c817b0e4c6428a9b078e0f44116841d01790f461e8841d95360f1c6448c850a1e2eb439b8c7c87a331ec59943938a16321454d8c05017e1b443f5888716661e2c1168bad041203640548c7c845b143c641822d024a086c49d895a827316a403b843a817b30145d68c831536121c644955f10c2220c3a5890d080613da051d36b10be223c9a6885d0fde219c243874107265284a4a81931cae1b0c3fb80a30dde186c09c8111017a04521e3c3c707a10f661fb856687a30f441ee813f08f20a141ec82870a1a144c32a825f0952124c1ba80a90dd50f7619f83d8817b02f42e343d987a2144c14286550ea224ac1ec83dd0a1a1bd424986eb027e02a431843dd85261434249847507f200021ecc6550ea21adc34086b9001e282c49585130db60f64149850d15c6124c23a82611f760004807900d1a86186c6c38a1506e90f661e886550ea21adc340892b0d72143437a849304c22fbc7e643d18caa1d440ad807709d20f1c1e886b90d6e0984340850d092611d460e8fcc87a31b6c142807707a20f1c00782870a1a124c23a837504fe097405380a91f1e3e9c3af900c87a3144c1e384e90a1a2ed21e3c389050b0a1432a8a49122a3feca8042858caa1de4001828508b6106c10f800f1286282c0ae80eb0a66098438385c3083906b63a681ac874b0e944d880672bd90f0e01e8068874b166c4d842c1947e0b021b1ca2700050d861cd966a86ab2764635427d86fa09f2177c01505dd0d4e19c8748865f292414740b983a202e2182c305225d0bde36a901a83fb07f448042c781ee280a162c3710a3d0b060c0860c809b0124026409b8006026a138c47b26b90486090846e84af059ca5d42418a1e152a11fc56f276e095c9f0422d84ba0ce428781252e160cfc4ba41ef8bb62d920f6c40314a905ee2878b07027e05ec2868b6882f72984a378b1c82830e5c17a82f708d904d64ca84d2823718f408d411d9cf60bf208dc2b704820d4a07cc28905c2003a055c433090a1204565409788c2145a02ac3d92405003e001809701f215dc02a811b149202ac14287551416003ca66801d0c5a006c2c4850f11e5003e04b80f90aee003c055c3c30155003e07c811b14920154a4c867d04c219ec00782830eaa0a240638a0b14f21e0c18b850f0d05046e56c80f98512000c52480f9023604740ff826502673954480411d8506025c02a8a4907ba046c03e850f00f60d8428686828237015452486b90a1613b45998a5b167e1b2458b40f9812e3b4c05540558e123664001850f0afa17ac2e08097288e0a241b186831492318402a89e91aa603e408d864105e20f1a08dc24f04a6004496d95ec81f3))))) (q (q (q (ReplayFast.packedGroup 6 0x25120dcc0bf0bea06e40e481d709d2062464841d783ae02f20e4c1b9017e17d405e81c903af121439a878d2c75072605e874d0a1a06e405f8077090a1cd4a4b92cf0632201c21f968f0392143c70941c98bb6138c65041b9827e17d405e83c7042a2d0ca90946f167a068e2878b0083230054011953b09be00840c2418f840a45c2066c0cd03c505062cf8b072d4a2bfa078c8910d7903be0ed85f514ba02fc1cb80f10f0a1e2c9a98887131a183c07782f50d2a330a078ca5d017e1cd206dc5f5017e0e5c0a080f0814f2efc10381db0bea297405f839706321c7c5b38b471226243c0d1866f03ce06440e492cf0f9e175406c80db014e063a0d1c1db0bea29741cb8b67168e19bc07841a193522d34b13408983b610342fa8a5d017e0e5c5a085530372144410e895303420a640448267041e08541bf89a916ce2d1c0ba86bf0e7a19bc0e441a18bea02fc3e893530f1621fc39a8b89125e2e42044c9530342154c5a0837d03b610342fa8a5d017e0c6414c898d04ce08f40d195b903ae028404486771351075e0eb828f05aa2b6413295670e661802044c0a10c2a1ccc04441b9977e081c2a98b4106fa076c20685f514ba02fc4a984c928de03643c2878b26a6221c14c826703720a3c2e9963b0a1a26a20dcca5d081a02fc0ed8553040e254c26480d90f0a4d4c4c6823d177e51bc5a0837d0632372c0448641051635944d4400580060014844845a800b000c28781b9001e292400182890ba6001401e857d050653c4139829500ea54ec25d82df046e354cb0d9707048617043a3836703ee11648294237acf64c749c0891d0eaa07ac11b4295800a06e40f242738506003c14480031492087c8ea872104e60b7c3298a3f004e23bc1b3864884e712ec002c28314920a54002827314f22b6214ac00f051229241748083000509ce007828914920b8417480f7000600142bb8ad9141659ec3aa80c7044e07ac45188d0800b0a240dc82732ace0012139c1570373003c5248289077a021c0ec402d805a00f48b481b90b4e39620dcc4b7005b00b40dc8086805b45b485681b9005a00020dcc3bd04c23962093c321027d0456a4a819b053a56ca04ac33f0129037e0c381270ad1025606f821f0a6a087c3aa839507c21c1c03e829311d6143c08a8099030a28fc20d82610d724e0498e84d706d202543c1411581d6008c03a88eb04820b2408a836b11d9045610f88eb04821474b3e845f0a1e06e45688c3717b2339405f82090326045406d41b9848259f422f850f04e62a5457d8a810bea06e463c4273acfa117c10f850f042a09cc62d8bfd19ea02fc3b78193022b20ec3c28105022a04dc0c24273842a59f422f850f0e9a4f641938809174e23ec6224241883e5942112c011003601ec2b441fd865a55820f6c1ed0dee1c0438486550db6089428684b708ea00041fb916925262fdc0fe92a4844b15e446241fd808616d438941ef9f2218147c941ed8a0e53ec8a3870d0e1212dc289828f2daa079601e8156837f0a3cb6a864083772e4c5ff8c02836b1ba403441b38a265b820d8c5050ba213420c4ccad0bb632a20bac1ef16d1054609f8b8b0bb62e1a0a4c56d10220efa090c4f1061d040625b82e681bf00840c340cd81520a52058c1c3079a0dcc2f040859e9610bc7c6405d963a0eb45cc405b856a035202cc4031f2500ee08d941d0b1d00be00c826100150066003800b003200bc902845f226a0e3c9018225016206bc04890550076033422081bb036a47b413f91930b6e016404291af01ca4edc3d787b70f664bb43c0887701be47f4ad092dd081e4c8402d8c9f00ba111206fc1e523f60ebc2c587ab0c36336a042c007001644d400c802f240a02c40d7809120aa033422081bb23da09fc8c985b700b202149c1834324020404a79863501be079427c90c481bf001c89a800b071e00640179205016206bc048905500b248040668441037647b413f91930b6e02149c18343276e1ecc43b87b70f021ebc97687bb29e60bac0da803b08be47f4ad092dd081e4c8402d89f90889021697587af110a336a02cc007001644d41c78019005e481405881af012241540668441037606c40da920301ce016202dc0850f5e1edc97592ed0f02516c20780ad0bf20fa444f4059876647b413f91930b6e44d401d82251d3e094c991918106921ebc2c687ab2e36187c02c805b0ec50336003800b003202c40d791350122415406f827f232603342579200819b00bc9029203019a44d41c793230f5e242425d9206819b163406640dfa26a0e3c0179205012241548f693230f6a21f425d84af240e4c4490040b1800e002c89a838f016241541dc8091088207340e3873301be1852058c0070016006401791350162481426091fc819b094c8c040b183ca352a017d1352406000c145828320aa464c01d8085051247b46f687af0f6e4bac3c08121016200bc2878d5318c2000c29584fd091a003c141828b02920ba416f857d2e0e15c429f83630b66189c13980cd030a0d0c468825306621d1a0a4c00f0006011c0df95672a76519429c806729f212bc82d85bb03c504861459055000606ec220809928ca019c6a54019857e001e0058019000e04840a4817503120544b6a4189809209847248173086a11d413083fd07ca13b4906813f0822008449e417584c205d425b903702e6) (ReplayFast.packedGroup 6 0x2f2208cc25f02310726212840300d1070609580248337066c02041bb95f25ac457a41b9ab5e2e320d4c33d08a609a20c4c47f0311053e0a781530c2a32fa0d1c37d0049066eb4480bc8313176c21d4179891a1dc40624163870e00920a4c3890049028e0c9873f090e028a0a2c4eb1639046601e8040821f0ce401241078cba0092069c2e10049032e0988024817b0b7c012405585ca0092023d5f512b901061748024807329840238a710072295c02a835d027e29b4535971710ce202c23d80bd115a39cc02083190b8a16740ef8a5e817b29b409f805514d611ec01c8a5706ba25cc52c4041808e29c401c8a5700aa0d7409f8a6d14d65c5c42f934d10ba2144001804114d20a1432a822b06d6297c37e94ca80ab14345388047827e0104534803914ae050c530404194da010428186f0808329b42838a7114b200e452b8a6106e64fec2ed813e8073009401c851314e100e609f850f14d629b423d8a61007204c432e88ad0632556a01cca6d027e176c39f81310a1e29ac01c804108f622e2020ca6d0bb62984535858f007211ec138886701960dbc405863914be13941578a5d267100e65368a6b0b1e5c5a015c3b709e9009605e802b004a143401c80470a16025402a8c128057011c2858039004a1434020802b0372010460387691725015602081c90049011e34780410072078c10a80250a1a011c27685a91686143c02a84d50bea5a942ab8075063207fc6364055808e00e42d480390082078c012850d042a3cdc6094047807201040f18215008e16a40e985db008200e410a81e30825011e1b980410072078c10a80250a1a13b42d480470a1e13542fa96a50aae01d418c831d03fe2ea2023c3730346009201cc0470a1600e42768b3e8073011c01c8333029600940419712807300942868cb10a1e2edc1b9815b0a161d0c020821518d2198440488030f3e1ffc4478503194a1b0497281952c56519c45a86f30382039c5c28039021d011e012850d1962010434780470a1e1bb402a8bb727d2202447d8c92808f00942868cb100562edc1b98041167e01dc3a18c0f017e0514069404183ae0092015c50f004b00940208219017900960238025020e29d454185f50a262aa40158040820f02f402081071c51044613b8cb2820f0094020804703c612f45549419050900ce2fa8f648057548454e40258056144c02381e3017a0104083850b09d600ac3a59409115a0dac18c802500661db40dd8f210c9a2c5c3668075020a4e3c1b3849305020dd2019c0bd008e078c02080a90066301a083c02b017a011c020805f850a0daca04403380be4daa015c0411c52011c02080bd0056503408c8c12805700940158106804b02f40208217008e1d2c0f18b93004a5a3c019860680570104023821b024a044418c893b029200ac71441498082136c6044107820e044605e804703c622b402041078082085c02381e30632041c38b85f508ca304c60385db0196266431c85a70d71041e08380bd0082502402341078082085c02381071826548460341078082085c02381e30065028e051810727bd04269c0803d14f1028e9b5885f269a085c05181090335017e43092cf11061dbc201805e80675ac442e93532676219c2fa93c71b0a1d2c3b6890d26e2227c018845d06960d34088803301b6058c34a832925ae3a1208cc041041a011c0f196b1035e02f4a0d84bd06d60a1478d89bb136e19cca6f4047a09a02f402380410e9e2a9410b941b06d604644308867259e202c1d48319181e50b405085c9028b02a464941198e9e2a9410b852880ab0dac1428cb106e615945e38bb6808f13a4020c119154632a40f180410632011c7cf8c0d017e17d40a5850b017a08544d986d10b52237c43f8f3700ea4d4c1b58b5518fe4dcca144047954602f410a8ca903c6011c02a84550b4e3cdc6064055817a2a8c10a8ca90e9a011c1d388090f16078c02a807503cd015632a8cad017a010418c8ca903c62a8ca0e8bb50e3e3032023c36b050a31fc5e38c748083010465481e3154602f43a6820f292d01060208ca903c62a8c03b8b3d067e142c05e85a9042a08da020c04103522a8c020800b00ee2cf4023850b154632a405e8607100e220c3688c0c808f0a4c023404180ea00bc1de804100aa011c08cc1f7167901560c480419952142c2d48075005e078c4d58aa312c6260c0a689b3176a082402a8441008202f483385571d421c6c2f885ef01521e641dd814880ab260c654850b0b5201d401783bd000605e41128119028a148cad0826100a9062600181a900ea00bc1fb8243106a48ac89f81890ecd090e13081a98882002c0c381691679011e0928aa3017a0f741218aa3195202f43038803111e154464d8c7f195a2ed40f18d4b27021ae415f8639088e0d5c651804708863032023c04700ce12d40d44243954632a40f185a7024a2ed410482379916155a107c0bf181907de6068aa3195213b428583c70371079e3b78c0c83c7121482681d78a1a2aa454e80bd0a1e29d42818143154106e605e868f03721bb4015850f012a075c2ed83cd067e1c7a0ebc00f042a17d4b49836b06ca384a015c68f0dda02f410a80bf0e9a17d4249833f03c6075cb49963b286227541b5888701424cec0158bbb28562ed20f1cc91192e503401282a1079a2f1c63841d7817e06241498001086e)) (q (ReplayFast.packedGroup 6 0x2540238a93174a31743b48c42822b31540a2817e820b05fc62b4095804a060404a85270006045423880470902041454a84bd14e5041608280950432011c24096b110ce202c2938003022a11c4a04860706d61354146814d172a2e7c18d86d72e0a04f457f414d822a0a3402380950a4e000c238940d183e314418d86d72e0a2cb409ed651056a03541344105812a086402384812d62217c9a681150a4e000c238802506fa0cec04a80470cba02cc1748105027a13a4596940d15fd04f654a94db14e5045604a801b0145025609e8c3f0a1e057c10a8095004a0cec0a68ba106e64fa440488010f3e1fbc32e94f9002a0454012865d067604f41be828d0166231c60c831b164d064e361820e822b045402f414d82be011c04a813d079a4fa440087ef06e61d5419d814d01d61e3c1ca84d10326067c02f89a306fa0a3413c81eb182e464406f831b01dd064e19d83950f1e134409e815f008e02541b9968d18724fa440487ff090a0854133889925ca30f430b8415039e174c0cb81d282bf2a2409ec09502be2a3c0238477027a176c10581b682bf0254023876902be2e8401281818676079a0afc047012a1da423f82150bb60534287815f01de060429b84630b4e2e5418d90668303011c3b482150bb61354a108503173d057e04a850f008e1da410a85db029a140c0d48b9f09aa50820a5c005254502560a6804702962a5462b8c45042a4f6404a848510122cb43c5807701ae143c5d3414d8a1a0f1c547414b86d60a1462b8c4506d60a1404a8b2d0a1e0dac1428a9500ee011c24284d5174e02a41b68ea100be0a340af413d8a1e29ca092c697004902662818a8c808f011c62d850d18a6006e012838909ce006a023c0991746143c629804709d22ca204cd3e910120dcc5488c4108f223ea023c6db008e306c199812502fe314c0ff804718361b6c092817f18a6052c19980992e2504960238c1b0db62a44475813d024a314a023c6db008e05fc62c8c53004a0ce417d814d09c23122023c2eb0e861b6c5488215067e04f45d1837303021d5410f839505260894023805f0d86064c012811701d61e3c1f082c909a20f6c2d986e728462ffc08280a90bbe0b9401e89e0808f087c3aa833f05d6107c06f858905de011c0d340df867e045c12080d501bd060636d813d17462a440fb8c52827b2f1c28780a318a504960fb8ba2814705fc02f80a3186e04945d3813d06d6077c012413d814630dc62d94091529049662d8a9506da5022051c17f00be04940518a91130a26245d1848310e9028e15b805f0d8604f4243818112da25c45cc83710146557c58e802510ba217c19f87ef269a223c107c1150c724dfa09eca87027a29ca092c05f0d86083c5488a87024a0dbc1388a88841f05fc02f820f18660dbc620847d101a0c640f38024841f085c02f86c302fe149c0c0822d04e20dac60281df86760a9a0c0c36f281105fe273818080bf017c61484e703be309202fc17f00be30aa0bfcc23184e077c6128a85004a0cec0bf8b9703cf0e1c15341df8a1a30ac0ef850f172d077e5428c2718421da4611405f9842309c542850d00be30920c0c0b718b9006e14281448027004c00d82770c7d05160a2818106d6009419c83b4830330d40c0940918b105160f381df0289079e61a81df83ce31642898ba5004a083c18c840d03be30a41b688371885083e10788ac83cf144c10784eb15fe079c23288ac83cf083c275874f0712141c33181e727ba22b43c483191632077c58d420f830211f42438c4083cf313c2758b248303139c54940b783ce049405b8a88827b0dcc09e941a824b086454340b783ce2a44b8b8867101602dc53981e727d22a1a05bc1e715260094548971710ce202c42f888f0bb61d041c38a870aba2a14107969d0072086c09286850706060405e80b70461083e54383190751079e0f381fb041b139c2748b2a83f70d4c01241e783ce139c5d241e783ce30cc0fbc4830979079ea0684e7186905fe23e80a9042e50ac42f882f0bb611ac1fb843c827b120454840ef965a2bfc3b4813e8183081c5838bdb162100ee01c835513ae0fd40cc8934802f2d9c5898b9104ea2d6a00ac03d002e098412f84b9002a061c012847502fe0104aad80ef03ce1d4401d836b0b4e04f40608b65160e2da4a388b6283cf03bc12f8a0b14f212e402a87ad11764b9c3948024802b03bc12f8a0b14f212e402a875525ce1eb445d8015054905060b7826281df005c07783ff07da098425c825f00820a1c95a81f704661edc3ca857b030e482487a88f103cd03be0fb857b04c2097c25c804105120a1c13f802503f60834aad92b500aa0a740c385a70016005c107816b0072050405480ef07ca1c447d140ef9f4e03bc807420f899e3dd20fbc57b04c207da106c261002e0af20fdc261144a098400b900d07da4a220fbc0171445079e01c8017027e3ba41ba40ef8ae64aec3db87810f5e4bac1c28f1d26ca5354a6c899f0dc652543f9888309ed029e07780a682ef124c2dc41538bee061a043c68f04be00f42d7825504c20bac25384092bf6031c0f381fb02a6000c01282b30a6610a424884691a86288c1de8177010e08d40bf87b50fda0ca41cc800a83cf095413084a7081201bc64040119a2e0d7c31b8d1480130a3c00880130012093a0f1d4cd1336166a0ebc29f09d2) (q (ReplayFast.packedGroup 6 0xb44391872b022e0e92022c00528ca019c0384043808612e4002404384c20014a32849306b1001612e8004807f049c0e1402f8b0e56040f48a1f064d00160028049008a00bc10f94eb1c92151c643402f808a001402482612a76559cabf801b29f253ac72485610a8a151c174955b046a566c1be82070f6a157c3f68731005e123436c82a8805f0bac0248e4905d20dac03a80070a1a01fc04b86590209008e00d850d0112045c0474005808a00bc0298261013202e417480bd127a087c287815b0df61edc3ca850d00fa006c002845f091a008c14582812d760244a9a80f10356066c09b882b0686016c01f808d00860fdc03582051f5a4aaa046c6fb0f6a1fb43db87950f5e4bac03a808b011a043403680c8811b43ac9ba90bc80db0e741b9806d063a16a466b406d95fa359c0ca80a2807f01a4171803f07ee3eb491b405b83860f34752809519a60dcc18e86c9156d008e129807d017a0ba4287850d0046044c15a940f01aa1294b83941304ee06fa011c02303350016017807b00fa0114130893d0a1e001435e96bb011a115c0bc4005808a1434017893d00a60ba400280b9017a0a3c036827700b501b610f81910335014e022802f00a60a1c13f837d05120dac00d806d0047008c2c4406d84c20114017806d091a02dc05395a1088e131a05bc02f00fa0984022806d091a129406a893d29f2117c287815b0a1a0254013809f088e112420b890708622374421852b01de12b407388d1014a478a04acd3d03860f3475286ff064e3cdc2d48adc80db087c0c8806d0ace0fdc1fe800080db0354b3e893d0a1e143403a81c3079a131440487ff012a070cb3e807b1d4a03140bc805708ae101420b8ceb063a1b245564053843e23ba017c0450a1e01b4130804529f201d46e580530602022401780a7055a0fdc6a5842d2a12485a029cdcb00da014c00d825304c2011437d94f92a761ed43f6850d00ea066c1759561016e03a46a982f1022a045e265802917961fac14f411599be01a422f850d0d42045a074c50d051e3bfc3a38a20816f1824074406d80a6094c022953b016e087408a806d033504560a783150e46583205bc05305d2098402294f90a1a01d46e580b70602022401787671462088c1cf40b79b96094cab3953b0336558405b8005051e50cc2e7907a800b0014b838d53012e16fc2e1968480a7006c1298261008a1beca7c87b50fda01d41b5828906fa0e1c143805301d2117c1b5850d022a07f4047802f07ee57e208bc2070209045622f836b0a1a14ac29685030c86352c10380df05d6041408a859f048a0f0208ac11506461fac2d841158e8a0c841938038820b0c941af83a710122004401879f0f161fbc447876f15f22bf4560819314fd03be692805481d3117c2868d3d038604fc05383211a760c9c56e40538036094c37d87af0f76143405b89330ace41ec51880df05d6558412480532ace140c0628a430841037e2a9808e816f1d9c09f81c300ea00bc00086f906422b542428d3a80db01b49d440a780ea025204cc21f05d21d54475865b004e045c084931d0336089c39c408f83b6068418f8a5d0e7e1b0c19380a6808b01140248e4929ba11d42498a9f008a53ac2b080491c92556c174811b07120df41b580550a8e01d400384750926098400d808f02b60a4c04c408f809254ecab38a13059217f4af44045808a0e24174849303d9011605b80df050e537414083cf017a011413086bd2a6a5aec047862b00061454ad18d5903561b4c1c840df84c211d4249800300020f643b340b78926098405b83591b6902de13086fb0f6e1e5406f80b705d1037e13086fb0f6e1e541c384531c6602de23a849306ea00040218003095a1d9c6eb814b09363eb451840a3872e02fc385409980221a3403a8497074e202499d878b0ede06ea04ac767005d020e365802480bb53e401240478cc6009200dc0470036017458e80830129017602381c3150e30cc00d850d01322e6402e8c3508fe123c09c40998a1e006a02fc53700490176012804700360174ae7867f09c630ba02ec0470386006c2868c3718662a1c293805d163a03a410f80df00bd02560238a870036149c0ad821f00ba025461a87552cfa24dc19f8293072a40f41308589127a070c383931d015228344834095808e2a1c00d852702b60174619850d186e16a40e1802510de01d40c4401b8036025404c81a30145026604a8099008e13a458e4099812a026405b80d78fc2009204cc047186e006e00d80959862011e04a802501ae026419c80472cc60412023c0d7004a025408a809909ce2a3c02380ef17424fa4401888f10021fbc404879f06e6085419c85a9027a0df40c9805e827b0f0c05940ef804a0d4c04cc0d7013202541068b2681af026406b80ef0a1e2bfa077c09901ae00e42868047035e03ba06bc0d70a1a00942878339025624f40a1813d09c231320a1c4e1173904f606b802502560ce449e813d09c22a2a09ec0d7004a04ac19c893d008e1da42708c3a81af143c09e40998132035c286809509da317206bc099012a056c106810501ae144c5d040d7812a056c1068a8f008e30fc23f81152bc620243c5879f064202a406b831303c205a40de4099812a0514023809902861da427680951885050e04a84ed0a1e2e9204cc0990a1e29cc0a18a88828b13b408a413d8a1a) (ReplayFast.packedGroup 6 0x35a2035c6db0a1a124c23a8ef714ce44cc5fb404d801212ac00d8071091a01fc0048015000a0be40358619149a0334026811700e60182035c00500d62932038c009002a01c203fc493091a14ac296844f089a140c53b895902a901c6002877700d601c40b2840317ed01c61ff83fd2b3901ae09f806389da334a030c2b5022101461668a49063200eca7d85090a06141c249847506ea3bdc29d8a19167602a4456815109da2bd2025c009007612e40ec800880770a2400480150596001416982c3046a0b441b5828706fa0e241c3801b0d72061c025803b01bd012e00281870012005435c829d000e11040b48039002e05cc068868d09161a6c20584ab244900ee143827f05960b4416983870712012c0048015000a0994185801b132a04d40028009002a0be40c386b90076117c066803e807700140c382bb007611e414d404b8956002200ec6f501560c84a3a400d8bea0c943a685dd10024d4c4c6889f052e078453f81992a4d0026012800906720cb412f801d001a143c2c7401d8012097c1968339040e00360048a49000a0b3401b82cf0632006c00e84bf29e60d0c5e287b50ffa062c00295ed221e0c0c0ab86e90476117cb37855906ed0026012800902620032007c2d501ee1e3c0ae8a0b0eaa071413e88d0801b0074020803d000a1904004823900960ac4125800f0c2a0034001404b800a04ca007c005003a002411c80410c820c34332830b0abe137405a87248013009403080090f820074059800f00c200243e08005009601ac03182810516062c11a87af25d601441a180890119018e035804b001e018400487c1003a018c03f828304f209dc04480710db2568203fc0050bfe02242cb8a4a80d7012c007806100121f0400d80050006062c11a87af25d601ac050828100a20d0c03f808d80160fe48c993750fca47f203fc0051e3229744e181db017e1d2c24e406b8006012c00782550b4e018400487c100360074002828f00c609dc0358b7b023e01cc04d8071800a002c0c582350f6621dc3da887d07f248148f6877d240d01ae52e89c309de076a031c7c100a30074aaa85f28097003c12a806100121f0407b801b003a0014347878f0b5a282c025843f29321d542b588d10e720d0c13c8675048206340f581f501fe4ffc2f2853119de117c11987af25d6014400583f9232647f419b905480a3001467782330f5e4bac103805100c60fe403581291eb610b4800406b82b23d82031c00519de08cc3da87ed0f5e4bac1cb8d3902da05bc01c832b065202fc17981dd02e202a43348b1080a300143b3813f02de34e2025c06100121f04025805104822c82028c003031608d43da887d003a0a1434780050be6075c30984250c8a0fe491e404b80c200243e08003031608d43da887d001e16b400e82850f1e1a3c14780fd152e09f42f981d70c26288432287672479003e002826502660026012800900c2007401e89f100360014031850d03fe031c00786b3022e0c5a007c00503fe143400d8117031608d43da87ed05d6006c002842500a20284025800f2d761a448f8845f02de0c8c035803880a30a3c77f805080c700f40598003007a27c425382eb000a018c025807103ae2454aa784931a8501c6001818b046a1ed43f6800f2d76124c3484063800627c41478eff00a2000c304849320f501460c582350f6a1fb41758a21001f00142128767118e07e491e4009801212ec0304009800a0994126806101ee006c00e805103fe018c00795cd1d02160c0044063803a27c400281ff0a1a1ae408b95ec80a3006c001811b00e200942c186b9000a0994185824b049a00744f882b309ba054c13d828f0142024c0318051028e06c2038c0030b060014132824d00c203dc00e80712b9a002474040718442000c2c1800504ca0c2c1258061003a137408f88910e49018600e8041007a0094030800502661902030c01d008200f4331801d055e006c030891d000a061c08b8063800a57b2030c0050926055a028c0051796132c01483b100c501160228f52803b0074011c2d100490076143807104be0a240028061000a00dc011828900e2097c98692bb0f5e4bac169827f003a53841a1830309ea535465d401d80461c3400282d300e2097c00e84a100a20f2c03f81572cba240203fc30906b614841c685090f3501460388307000a008c12f805105a61c3400e8da90c5655dc3ab850f071a0ae40ab89010a5e164200ec0710046097c31582d3000a0cd43568cb9025a287400e859b120101c60118005007a19042568995120101ae1af940080470a1c0114063817e03643a2864a80c30c0c029cdd709e9008e01182cb0049008e144802307f2001401b818b25761edc40a876714aa010ca849587114a01161ef8f5480870e049a04023800a00dc0c592bb0f6e1e540c3802506d60a7401186b1027e00e41c3820700360ffc00080430b4e08bc06080a92046095c07080e303b9010e002826512025acc0574023800a00dc0c592bb0f6e1e540c3800b1ea63dbc011816b1dd200e2011c005006e062c95d87af25d61edc0058f531fde3dbc7f8816b0d3e08fc4bf849704ea09fca6a8fa0800b0094002812b000a12e4011403f838600fc69e8add1a76334c1934023800a5194033806100c6010c129825d04c2114c022845f0396131c00d850d00462c14aa795610716)))) (q (q (ReplayFast.packedGroup 6 0xf414380d280a748148e3918900a649fa026c00506050036004802b000a12641324001801a00ac00480010976034a000c287004a0e1c00682dd06d600ec01a955d0f6a1fb43db87810056001413f801b009a169c12a800108be04ac00980dd00c605bc06080a90071018e1fc800920fa411482a904f00a71a7c0b7947a8003001402980631bae0002031d3291459014e1ff8374809b00ac004800504ca1264480403b89720036015800900aa003401d804b800a00f4181403b805600340a08035001208cc3db8795002a100c8f388e1220d00360158005030e00ec0a08009017a015431c800d0096117c026813e809700ac0048055009600140f2404b87fe0054004825b23b900360158141000a061c00480550c7202f42d3804b08be013401b800c809b00e41b5802b004a00141c3837d071205d4103801b08862c445c78b5901521d0c162404b800a169c01b81568077100c01b802b000a002402a864104aa0fe487840378056002425b8054801b00ac002800900aa190401a8499139e0034347856f0056001401a800900aa190411987b310ee02f41b5828704fe006c24c89ef09b211cc0cc8167262a110c24b400d8ade00ac00280250012015432082330f6621dc3da87ed0f6e1e043d792eb047a02f41b58287070e09fc1c4801b093213644f783e308e601ac0cc94d529b24c541a8834f0bc61f34104800d0e7e036a015c02b00762924002825f060500ae031804b004a00ac16b8005006e109447f87af05b60a04029842b1b2a0132031c25f006e00ec524800500a62954109804280a71d9c025c02500560b5c0028037084a00ec16d8ff100123ed430d86e904be18ec7f64037805600dc029804b1b2a097c1fd820480a7097c01b803b000a012c21b84f480971d9c01bc25f006a00ac01d8a49006e07443f2804b0806022a025c02b03a21f94012955d0f6621dc01582db05ae00ec002910f2bda012c0294037800a292401d803700c618744808447015d018e0128339027e0cec03b84ed15b9014e5be926a80971ba4993853d0c7500de01d83ff000100ae01d802b04be00dc002821304b100de01d800504be055a015c0050076012c01280372aba00ac029806305b2109412f80091f6a1ebc97580651fd22d241408fa080cb0014109406380121502029c04b00560094002803b006e55743d988770002014c12f82d91fda18147368fe90cc6018c01d8005084a00247da82811f4203d41a28479157d018e0028425001202c469981c71e2d014e004802b0a820092025c3f904be012c01d856f001205a4201890b2389012e01d825f00e500ae002803b1492014c12f804b084a018c6eb83f70055018e002856f00123dbc7da84ff1ea5012e1fc805304be001401d803700c655743db8795001213cc201806900964712031c05304be001401d80372aba1ebc97687bb04a2002417190c1204643c415180650802018c1f790bd1a8243a420790eb088e108a029c02505b200ec002825f00a6001401b955d0f6a21f4004807f1fda380c7da407f801201cc201825b238901ce20190f080cb091c1fd90b680c700141e9404d801200148038fb900ca3e92025c169021500ee25c802500760024080403b850e292400a802505b20b0c16b82510012001495a8bc50f5e1ed443e803b009a012c39680631f32406424f861b03e6175c4604063801200143968015009a018c21a842f1cc6403c803822907d63ff2026c009000a0bdc80b8e631f81012e01d802505b2005452482d7000a4ad45e2804b1ef2406420584ab2021012e01d802505b2005452482d7000a4ad45e287b310ee1ed443e87b70f021ebc3ea87bb06d6094419c83190012018c03981031f36388c02680e50b1a403c0e1813f04220e840b08809009614f431083a327c1012e0048103004a00141558a410096401c1e482291ff901ce01282d705b200545248005256a2f143da887d00760024002849509561d6a031c009000a3d847318f4c809b101c13f8fae8077009416c801514920b5c00292b5178a1edc3ca8009009a00ec01282d9002a292416b8005256a2f1416182510012100c1db849f014a0f1473b87b70f2a1ebc03195832171018e30d81f30b6e175c13f8a47217d00ee01282d9002a292416b8005256a2f143db8795001200ec026c40323ce560c883403b88060ffc01282d9002a292416b8005256a2f143db879505860ce418c804d0076560c3d988770f5e4bb400a90ff038604fc108806321f62e143f3840e80c700541148b22809b005400490c902d204fa025c06b025e0e1c1e6403b84b640a2009c1c3027e084479b807715b50026012804d00960cec19c832d007600249da854700c6144c0d9953500260b22031c03b05020024166831900c6028400a80050956071c0e6850f0022124c23a8b7b143223a485088ad04061cac05d83670eee2fcc55e4063801200ec9da854714920b3c166953505920d0cb7080810a960a0400a82c3046a1ebc9758005095601cc03f8063080608148d5407f800a3ebc7b3840b1f51018e09f806300a101ce0028f5f26ea4014201929c80e30d7c1d4406b817e030c056404d8096094419d8339065a00ec026832e80a30f9c212404d8012292400a82cf058608d402882670f6a21f41668319007601ac02681af0a1e0dec23a85bd1dee28645fb88ad0d36) (q (ReplayFast.packedGroup 6 0x1924040808d04ee04dc1a180a325721b5c8ea917b08be0a3c2c2803500b6000406086a107ee014c0358f5f0f921f1c3ca87ed021a01b419540358036002405b8034805f00240c3402b80120094003c009000e041c0c382610249001e004827f050e058c0a4809f0512068c0c3826104a6001c03284b7272e01d400c8493017251d4055831d0349006602c83f70031001e0c3807d02b602c405a80070b0600ac04280d500f201a42f6402b805e0152003c055030e01f403a815b000e00bc175807901da1e8419487310fd205dc24987bb08d2012c4fc802a805f53cca3a8493006e01140178a9f18bd027e004821f127a0a1c13f8187147e009c16082ef030a0244130809f0142026e04c905901720fc404d40a1a9d6151c2c080a08013292412f800880d31a9c8fb402180d20fdc010402583b20092030c0610049003e007802481ab07f401240018002063a016c001005903463c780248193000449440c580020472061c27d0049030600090aa817f00041cd40bb84de009205cc0011cb102de0008290816b000481b40b3a4da0092058c0010ac502be81a8024815b00041b040a7979a0092052c00105f9028e4d180248143566c012409b8002278a04cc00113c1025e0008704812b000449a409384d60092048c8ef0049023e000951280f301e4012408daca20092045c0eb00490216363802480ff0004abd4077800255ca039c2b3004901c6157802480d7000488c406585a60092031c00122690166000913e80a700048ab405180023e22026c0012065012e0009112808b0004856404380023d2a01dc0011f1900de0009166806300048ac402f800245b2015c00122b90086000864680230044017400d800224d402a829d002d002612e802500120b5c166800d02b60cec010802b0002365477b849309722b9a015c001051e12e477b8d0f2a250086012800905ae0b6c0e4800d00360cec16683190a1a008414081d12be600c2010c1c902621434147801b1a1e00842768403005500c600081d101420c646ca93ff0fb60ec45e584cb0c1200a433b8183035a1a6c6728103068a447a010c0010ac640ec8b88f910042063c8b1803108720344022400d85ae0c64006833b067200e437a8a19003606b40dc84e7170d003616b83190a1a003405081d106760ce40e4804d0035003628682db05ae0c64147826700360cec19c800d0042072409884670b52422a010c00122e206d48b9400d80722e3ca398b6880130024006850f08ea124c029400d804a0024091801b06760c6401c800d014204fc23c83870042144c02140218b1e00e410a817b0c490036000831104ce048c09f85130a1e426c24986f5115a05d48b54009821e006c012833b063200241438281001a0084029800107fa35c2010c4930a1a000422f80511ae2100c7c98f810b6e0bf402588a71f290036000953501420cb419d8207063201ac286804d0086191c1f9806880130004087801b004a0cb419d831900120a3c133800d00a2008402984750a1a00dc01d8f4a80430144147845f0926143401a80011ae2100c7c98085140231ba006c001003600e409f806500c61434054807120610026000810f004a0cec128836b05960b6413f800900b2014c01d800d004207bc69d40598002158c6b88c6f00b213b42018f951f023dfc7c194b70c3616344458e9105fa08a40428a1a8013002401c813f015200345888b130b520302038c001072e00e4031908b08ce067473086030bea51cc9b88b69168e1f3c370866f01e501ae01c813f00d611f423f8b8680d700e405f80a10632010c06c8663259e0b9c48a814710c2201c9d18521138e1cecaff4065807204fc84d847d003600e409f909b00c6214c4568b6480c700e458394731621014e0008a291f1d01361038039027e010c23f846680971a6c37483ab15fa06b468e40458386331c0d68ade808700e409f80bf01b24b3c403807116d20d945b24037800200dc01d8f931f223e3c3028435198d00ee0008d7102d210048564037807204fc23380a928e62c1a01ac1c3198e0f340d6837315bd00ae0008f93084a0214669402180020082004c00100123d2a010cf910d363e52006c001001a3d2c21a8f92801b0004004843522e20004182813b21610026000901d207e40b4a72903a800b12fc29680fa800300d40158009000a0004132849900750006000802b0012018a000c00d00020024015804a800300ac004800d007a01540698255002a169c0028001006e010c22f8493091a1434010844714aa0dac012838700a6006a021c02b0012003412a80371d1e001400a803d00aa00040058043008a05f409f826d03860c6c3814045801a005423a826c806f003400a8255000a33bc012803d03164aec3d787bb006e002401580d306d601542d38001070e0e2400d804d08be124c01080532b0e10dc0224053840e00ac0028001001600240e1813f007e3cdc18d95fb199101360028001001a00f400a825519de062c95d87af0f7600dc0218766806f00ac0028001001600247cb8fb511ae3f9a006c00d000a240401ac4b9006d00060158009000200d4025c34101f100d6015800504ca002424c8035096e00ee0028900806b0004015800901f1000601d80350002012a01ac3f9005600ec000804d006a062c95d87b50fda002412a8052809b000401d804c80c7) (ReplayFast.packedGroup 4 0x264033946500ea00641b5850d00ba037cab08e8f28f20f54178805700ca01cc04d80050401009eaaa803d094e022405340258a1a117c01f40118112066a006c2650192265425984b10081000e008800300360004004800d004a00540418265019200744ca8071015e02fc08b84b30165009600680110006006c0008009014a169c08c807f0016117c01289c303b628640658033178500960008011094e2dea006c0110006000400481a302c605240128015000e019401180b5001900960008163044205240d1836b0022000c00d8009004a555401e825500ee01fc0058491089e037c6e084a71d1e0f5c01184fa804b000c052401f802a0172008c0110012000c00e8015092601fa00ec2651caa0322008c0030012021c13286b90192029425889948007007c001800104c201d40048019003a124c05c84b90049000e00f814902c6068c13f828706d6094c000826100ea000c00d80090032007406f80bb0021007e130805e80030704000400b80160fe4031400784ca12640644001800e035c00480070082011c0178009000e010401e80bd0036008400081fb00f601f403a801f092611d4016401f80060a3c0308bc9005224345e540018012001c020803d005e00840138a3f03f601ec03a802b017a18ac00d815b043e07c400f81850122))) (q (ReplayFast.packedGroup 3 0x1acca6696fd019e01bc22381cb004a361c047400f800a0024000801b00060044052803d01a6010403f845f0b4e031400580770a1a1d54063843f011603440f185f3001e5bf40618207088e06346c38013004200a41fc816f009a00c401c846701522c5458186e50dbe036a014c03b00a210b402140218b9a02740e14013884a02b400940118a1a01d4a9d826104a6006404c8067005236d4a328011004202f40389479197e045a002c0030a1a006c000800906d60a1c13f82890346058c00280a500ee01fc005802b01be0f54223808f004900ae21f810901165bf42998447039d00161308253000900a63aa81d4800b) (q (ReplayFast.packedGroup 2 0x2c0278023000e01d412995670032048406f400b803e0054286800b0192099400e8007012a1684049829d016a005a005c36b003e0054286807504a655fc00c80df160a0a7403280b5002e025c286801500ea006406f9561019a0a6a002c0030036000400480050022029403b807f001600f4020800f004e) (ReplayFast.packedGroup 1 0xa00540048001001a00140008009009212e472480408003002400d8003000a007c00a850d00020dac14381a302c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35709 : (runProg 6 (evenMask 217) (s35709,get4 s35709 0) p35709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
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
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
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
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h44 h82 h84 h86 h88 h102 h106 h108 h110
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35709 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z6857,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),(R Z4551 u96 96),Z7646,(R u79 Z754 79)⟩,⟨(R u36 Z1837 36),(R (R Z5418 u26 26) u87 87),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2860,Z6122,Z2860,Z2860⟩⟩,⟨⟨Z194,Z3827,Z7002,Z194⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4767 u72 72),Z7773,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u36 Z2047 36),(R (R Z5537 u26 26) u96 96),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z3051 127),Z6346,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4050,Z7156,(R u65 Z452 65)⟩,⟨Z1364,(R Z4907 u26 26),Z1364,Z1364⟩,⟨Z2347,(R (R (R Z5722 u96 96) u102 102) u120 120),Z2347,Z2347⟩,⟨(R u110 Z3215 110),Z6599,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z612,(R Z4354 u87 87),Z7333,Z612⟩,⟨Z1533,Z5047,Z1533,Z1533⟩,⟨(R u113 Z2575 113),(R Z5962 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3378,(R Z6749 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,Z6890,(R u65 Z27 65)⟩,⟨(R (R Z810 u72 72) u96 96),(R Z4620 u102 102),Z7671,(R (R Z810 u72 72) u96 96)⟩,⟨(R Z1922 u102 102),(R (R Z5443 u87 87) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2930 49),Z6163,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z247,Z3873,(R Z7040 u82 82),Z247⟩,⟨Z1248,(R (R Z4821 u26 26) u72 72),Z7820,Z1248⟩,⟨(R Z2108 u42 42),(R Z5576 u26 26),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u44 Z3091 44),Z6454,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z496,Z4098,(R Z7216 u82 82),Z496⟩,⟨Z1413,(R Z4958 u87 87),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5791 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),Z6644,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4386 u26 26) u102 102),Z7450,(R u79 Z647 79)⟩,⟨(R Z1627 u24 24),(R Z5098 u87 87),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2635 113),Z5998,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,Z6783,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,Z6920,(R u1 Z44 1)⟩,⟨Z935,(R Z4700 u120 120),Z7698,Z935⟩,⟨Z1978,(R (R (R Z5478 u87 87) u102 102) u120 120),Z1978,Z1978⟩,⟨(R Z2987 u26 26),(R Z6210 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3939 u102 102),Z7097,(R u15 Z309 15)⟩,⟨Z1282,(R Z4847 u72 72),Z1282,Z1282⟩,⟨Z2189,(R (R Z5605 u96 96) u120 120),Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z6522,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4146 u96 96),(R Z7236 u82 82),(R u15 Z524 15)⟩,⟨(R Z1443 u96 96),(R Z4977 u26 26),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2524 49),Z5824,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),Z6707,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4426 u96 96),Z7590,(R Z695 u46 46)⟩,⟨(R u106 Z1758 106),(R Z5118 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2731 113),Z6028,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3506,Z6816,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,Z6980,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4740 u72 72) u96 96),Z7738,(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u36 Z2031 36),(R (R Z5510 u26 26) u96 96),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z3009,Z6256,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4014 u72 72) u102 102),Z7120,(R u1 Z408 1)⟩,⟨(R Z1336 u82 82),(R Z4877 u72 72),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R (R Z5660 u96 96) u120 120),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3186,Z6557,Z3186,Z3186⟩⟩,⟨⟨(R u44 Z569 44),Z4186,(R Z7265 u82 82),(R u44 Z569 44)⟩,⟨Z1494,(R Z5006 u96 96),Z1494,Z1494⟩,⟨Z2541,(R Z5863 u120 120),Z2541,Z2541⟩,⟨Z3323,Z6730,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z732 15),Z4498,Z7620,(R u15 Z732 15)⟩,⟨(R u36 Z1821 36),(R Z5161 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2777 u22 22),Z6071,(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3574,Z6836,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,Z6863,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R Z4598 u102 102),Z7653,(R u15 Z760 15)⟩,⟨Z1886,(R (R Z5425 u26 26) u87 87),Z1886,Z1886⟩,⟨(R Z2881 u24 24),Z6132,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z211 1),Z3832,Z7009,(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R (R Z4804 u72 72) u87 87) u102 102),Z7780,(R u88 (R u86 Z1117 86) 88)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R Z5541 u26 26) u96 96),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u127 Z3062 127),Z6407,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z470,(R Z4068 u26 26),Z7171,Z470⟩,⟨Z1371,(R Z4912 u102 102),Z1371,Z1371⟩,⟨(R u110 (R u106 Z2381 106) 110),(R Z5730 u96 96),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u110 Z3220 110),Z6607,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4359 u87 87) u120 120),Z7360,(R Z616 u108 108)⟩,⟨(R u86 Z1544 86),Z5052,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2596 49),Z5970,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3395,(R Z6754 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,Z6898,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4640 u120 120),Z7677,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1928,(R Z5452 u87 87),Z1928,Z1928⟩,⟨(R u113 Z2946 113),(R Z6182 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z262,Z3878,(R Z7044 u82 82),Z262⟩,⟨(R Z1259 u26 26),(R (R Z4825 u26 26) u72 72),Z7832,(R Z1259 u26 26)⟩,⟨Z2135,(R (R Z5581 u26 26) u120 120),Z2135,Z2135⟩,⟨Z3106,Z6470,Z3106,Z3106⟩⟩,⟨⟨(R u106 Z500 106),Z4108,(R Z7220 u82 82),(R u106 Z500 106)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4963 u87 87) u120 120),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2478 u46 46),(R Z5803 u102 102),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u127 Z3252 127),Z6652,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4404 u26 26),Z7476,(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R Z5102 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2664 36),Z6004,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3464,Z6787,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,Z6930,(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R Z4712 u120 120),Z7706,(R Z941 u20 20)⟩,⟨Z2006,(R (R Z5496 u87 87) u120 120),Z2006,Z2006⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6224 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3978 u72 72),Z7104,(R u15 Z318 15)⟩,⟨Z1287,(R (R Z4853 u72 72) u96 96),Z1287,Z1287⟩,⟨(R u44 Z2198 44),(R (R Z5622 u102 102) u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3151 127),Z6534,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4154 u102 102),(R Z7241 u82 82),(R u79 Z543 79)⟩,⟨Z1454,(R Z4982 u102 102),Z1454,Z1454⟩,⟨(R u113 Z2528 113),Z5833,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),Z6713,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z708,Z4456,Z7596,Z708⟩,⟨(R u36 Z1773 36),Z5134,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2739 113),(R Z6035 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3524,Z6820,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z6984,(R u65 Z126 65)⟩,⟨Z1037,(R Z4746 u72 72),Z7742,Z1037⟩,⟨(R u36 Z2035 36),(R (R Z5518 u26 26) u120 120),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3018,Z6271,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z420 1),(R Z4028 u72 72),Z7128,(R u1 Z420 1)⟩,⟨(R Z1340 u82 82),(R Z4889 u72 72),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R (R Z5677 u102 102) u120 120),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3195,Z6562,Z3195,Z3195⟩⟩,⟨⟨(R u44 Z580 44),(R Z4320 u87 87),(R Z7275 u82 82),(R u44 Z580 44)⟩,⟨Z1499,(R Z5011 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R Z5869 u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3327,Z6735,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),Z4508,Z7631,(R u15 Z741 15)⟩,⟨(R u36 Z1825 36),(R Z5169 u120 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u86 Z2797 86),Z6090,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3581,Z6840,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,Z6871,(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R Z4608 u102 102),Z7659,(R u15 Z764 15)⟩,⟨Z1896,(R (R Z5429 u26 26) u87 87),Z1896,Z1896⟩,⟨(R Z2885 u24 24),Z6139,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),Z3848,Z7016,(R u65 Z226 65)⟩,⟨Z1141,(R (R (R Z4810 u72 72) u87 87) u120 120),Z7795,Z1141⟩,⟨(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R Z5555 u26 26) u102 102),(R (R (R Z2081 u72 72) u100 100) u120 120),(R (R (R Z2081 u72 72) u100 100) u120 120)⟩,⟨(R u44 Z3074 44),Z6414,(R u44 Z3074 44),(R u44 Z3074 44)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4078 u96 96),(R Z7179 u82 82),(R (R Z484 u26 26) u42 42)⟩,⟨Z1389,(R Z4918 u120 120),Z1389,Z1389⟩,⟨(R u110 Z2390 110),(R Z5742 u96 96),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3225,Z6622,Z3225,Z3225⟩⟩,⟨⟨(R u15 Z620 15),(R Z4368 u87 87),Z7423,(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5056,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z5986,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R Z6761 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R Z6906 u82 82),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4678,Z7688,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1936,(R (R Z5460 u87 87) u96 96),Z1936,Z1936⟩,⟨(R u113 Z2955 113),(R Z6195 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3882,(R Z7051 u82 82),(R Z272 u22 22)⟩,⟨Z1264,(R Z4834 u72 72),Z7852,Z1264⟩,⟨(R u106 Z2170 106),(R (R Z5585 u26 26) u120 120),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3115,Z6486,Z3115,Z3115⟩⟩,⟨⟨(R u106 Z504 106),Z4116,(R Z7226 u82 82),(R u106 Z504 106)⟩,⟨Z1424,(R Z4967 u26 26),Z1424,Z1424⟩,⟨(R Z2505 u108 108),(R (R Z5808 u102 102) u120 120),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u127 Z3257 127),Z6667,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z676,(R (R Z4411 u26 26) u120 120),Z7569,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5109 u26 26),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6018,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3489,Z6806,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3733,Z6962,(R Z87 u82 82)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4724 u120 120),Z7715,(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2015,(R Z5502 u87 87),Z2015,Z2015⟩,⟨Z2998,(R Z6231 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z366,(R (R Z3994 u26 26) u72 72),Z7109,Z366⟩,⟨Z1320,(R (R Z4858 u72 72) u96 96),Z1320,Z1320⟩,⟨(R Z2236 u108 108),(R Z5647 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),Z6539,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4168,(R Z7250 u82 82),(R u79 Z551 79)⟩,⟨Z1465,Z4989,Z1465,Z1465⟩,⟨(R u113 Z2532 113),(R Z5854 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z6720,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u110 Z715 110),Z4468,Z7604,(R u110 Z715 110)⟩,⟨Z1809,(R Z5142 u96 96),Z1809,Z1809⟩,⟨Z2750,Z6050,Z2750,Z2750⟩,⟨Z3542,Z6826,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,Z6992,(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),(R Z4750 u72 72),Z7751,(R Z1046 u22 22)⟩,⟨Z2039,(R (R Z5523 u26 26) u102 102),Z2039,Z2039⟩,⟨(R u63 Z3030 63),Z6291,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z429,(R Z4036 u72 72),Z7134,Z429⟩,⟨Z1345,(R (R Z4895 u72 72) u120 120),Z1345,Z1345⟩,⟨Z2295,Z5697,Z2295,Z2295⟩,⟨(R Z3201 u46 46),Z6576,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z586,(R (R Z4327 u87 87) u96 96),(R Z7290 u82 82),Z586⟩,⟨Z1510,(R Z5025 u102 102),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z5915,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3342,Z6739,Z3342,Z3342⟩⟩,⟨⟨(R u79 Z745 79),(R Z4532 u96 96),Z7635,(R u79 Z745 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5180 u120 120),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u63 Z2811 63),Z6095,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3591,Z6847,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,Z6882,(R u65 Z23 65)⟩,⟨(R u15 Z768 15),(R Z4614 u102 102),Z7665,(R u15 Z768 15)⟩,⟨Z1913,(R Z5439 u87 87),Z1913,Z1913⟩,⟨(R u49 Z2920 49),Z6158,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3861,Z7024,(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R (R Z4814 u26 26) u72 72),Z7805,(R Z1153 u24 24)⟩,⟨Z2099,(R Z5560 u26 26),Z2099,Z2099⟩,⟨Z3084,Z6446,Z3084,Z3084⟩⟩,⟨⟨(R u106 Z489 106),(R Z4086 u102 102),(R Z7192 u82 82),(R u106 Z489 106)⟩,⟨Z1394,(R Z4953 u87 87),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5750 u96 96) u120 120),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3240 63),Z6631,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4375 u26 26),Z7434,(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5091 u87 87) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),Z5992,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,Z6776,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R Z6910 u82 82),(R u1 Z40 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4686,Z7694,(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1945 u46 46),(R (R Z5473 u87 87) u102 102),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2965,(R Z6202 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3886,Z7065,(R (R Z295 u72 72) u102 102)⟩,⟨Z1273,(R (R Z4838 u72 72) u96 96),Z1273,Z1273⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5596,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R Z3121 u108 108),Z6499,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4136 u26 26),(R Z7230 u82 82),(R u15 Z513 15)⟩,⟨(R u84 Z1434 84),(R Z4973 u26 26),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2514 49),(R Z5812 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z6702,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z685,(R Z4418 u26 26),Z7585,Z685⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5113 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2713 49),Z6023,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3496,Z6810,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,Z6974,(R u1 Z100 1)⟩,⟨(R u84 Z1005 84),(R (R Z4736 u72 72) u87 87),Z7730,(R u84 Z1005 84)⟩,⟨Z2027,(R (R Z5506 u87 87) u120 120),Z2027,Z2027⟩,⟨(R u106 Z3005 106),Z6250,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4000 u72 72),Z7115,(R Z377 u24 24)⟩,⟨Z1327,(R (R Z4872 u72 72) u102 102),Z1327,Z1327⟩,⟨Z2241,Z5652,Z2241,Z2241⟩,⟨Z3175,Z6544,Z3175,Z3175⟩⟩,⟨⟨Z562,(R Z4178 u120 120),(R Z7256 u82 82),Z562⟩,⟨Z1479,(R Z4999 u120 120),Z1479,Z1479⟩,⟨(R u113 Z2536 113),Z5858,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,Z6724,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R Z4480 u102 102),Z7611,(R u15 Z726 15)⟩,⟨(R Z1814 u100 100),(R Z5147 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,Z6063,Z2764,Z2764⟩,⟨Z3557,Z6830,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3814,Z6998,(R Z162 u20 20)⟩,⟨(R u86 Z1058 86),(R (R Z4757 u72 72) u96 96),Z7757,(R u86 Z1058 86)⟩,⟨(R u36 Z2043 36),(R Z5530 u26 26),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R u63 Z3037 63),Z6319,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4042 u72 72),Z7144,(R u65 Z446 65)⟩,⟨Z1355,(R (R Z4901 u72 72) u120 120),Z1355,Z1355⟩,⟨(R u110 Z2326 110),(R (R Z5717 u96 96) u102 102),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u110 Z3211 110),Z6591,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z602,(R Z4340 u87 87),Z7321,Z602⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5033 u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2569 113),Z5957,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3352,Z6745,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4544 u96 96) u120 120),Z7642,(R u79 Z749 79)⟩,⟨(R u44 (R u36 Z1833 36) 44),Z5189,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u63 Z2826 63),(R Z6103 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3598,Z6853,Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,Z6860,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4552 u96 96),Z7649,(R u79 Z757 79)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R (R Z5419 u26 26) u87 87),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨Z2870,Z6126,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z199 1),Z3829,Z7003,(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4799 u26 26) u72 72) u87 87),Z7774,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u36 Z2048 36),(R (R Z5538 u26 26) u96 96),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z3056 127),Z6347,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4052,Z7157,Z455⟩,⟨Z1366,Z4908,Z1366,Z1366⟩,⟨(R u110 (R u106 Z2375 106) 110),(R (R Z5723 u96 96) u102 102),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u110 Z3217 110),Z6600,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4356 u87 87),Z7343,(R Z613 u108 108)⟩,⟨(R u86 Z1534 86),(R Z5048 u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R Z2593 u82 82),(R Z5963 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3380,(R Z6751 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,Z6891,(R u65 Z28 65)⟩,⟨Z811,Z4628,Z7672,Z811⟩,⟨Z1923,(R (R Z5445 u87 87) u102 102),Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z6166,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z249,Z3874,(R Z7041 u82 82),Z249⟩,⟨Z1254,(R (R Z4822 u26 26) u72 72),Z7821,Z1254⟩,⟨(R u106 Z2110 106),(R Z5577 u26 26),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3093,Z6455,Z3093,Z3093⟩⟩,⟨⟨Z497,Z4100,(R Z7217 u82 82),Z497⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4960 u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5793 u102 102) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z6647,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4388 u26 26) u102 102),Z7458,(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R (R Z5099 u87 87) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2636 113),Z5999,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z6784,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,Z6921,(R u1 Z45 1)⟩,⟨Z936,Z4704,Z7699,Z936⟩,⟨Z2001,(R (R Z5479 u87 87) u102 102),Z2001,Z2001⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6211 u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3963 u120 120),Z7098,(R u15 Z314 15)⟩,⟨Z1283,(R Z4848 u72 72),Z1283,Z1283⟩,⟨(R u44 Z2191 44),(R Z5606 u96 96),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u63 Z3128 63),Z6523,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4147 u96 96),(R Z7237 u82 82),(R u15 Z530 15)⟩,⟨Z1447,(R Z4978 u26 26),Z1447,Z1447⟩,⟨(R u113 Z2525 113),(R Z5825 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),Z6708,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z702,(R Z4428 u96 96),Z7591,Z702⟩,⟨(R (R Z1761 u100 100) u102 102),Z5125,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2732 113),Z6030,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,Z6817,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,Z6981,(R u65 Z116 65)⟩,⟨(R u84 Z1016 84),(R (R Z4742 u72 72) u102 102),Z7739,(R u84 Z1016 84)⟩,⟨Z2032,(R (R Z5512 u26 26) u102 102),Z2032,Z2032⟩,⟨(R u106 Z3010 106),Z6258,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4016 u72 72) u102 102),Z7121,(R u1 Z411 1)⟩,⟨Z1337,(R Z4879 u72 72),Z1337,Z1337⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5661 u96 96),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3188,Z6558,Z3188,Z3188⟩⟩,⟨⟨Z573,Z4188,(R Z7269 u82 82),Z573⟩,⟨Z1495,(R Z5008 u96 96),Z1495,Z1495⟩,⟨(R u49 Z2542 49),Z5864,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z6731 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),Z4500,Z7621,(R u15 Z734 15)⟩,⟨(R u36 Z1822 36),(R (R Z5162 u102 102) u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2778 u22 22),Z6075,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3575,Z6837,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3619,Z6866,(R u1 Z15 1)⟩,⟨(R u15 Z761 15),(R Z4600 u102 102),Z7654,(R u15 Z761 15)⟩,⟨Z1892,(R (R Z5426 u26 26) u87 87),Z1892,Z1892⟩,⟨(R Z2882 u24 24),Z6134,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u1 Z213 1),Z3842,Z7010,(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4807 u72 72) u87 87),Z7781,(R u88 (R u86 Z1118 86) 88)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R Z5551 u26 26) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z3063 127),Z6410,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4072,Z7172,(R Z480 u26 26)⟩,⟨Z1381,Z4915,Z1381,Z1381⟩,⟨(R u110 Z2384 110),(R Z5739 u96 96),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3221,Z6618,Z3221,Z3221⟩⟩,⟨⟨(R Z617 u108 108),(R Z4362 u87 87),Z7381,(R Z617 u108 108)⟩,⟨(R u86 Z1546 86),Z5053,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2597 49),Z5978,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z6755 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,Z6900,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4644,Z7685,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1930,(R Z5453 u87 87),Z1930,Z1930⟩,⟨(R u113 Z2947 113),(R Z6186 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3879,(R Z7045 u82 82),(R Z268 u22 22)⟩,⟨(R Z1260 u26 26),(R (R Z4827 u72 72) u96 96),Z7840,(R Z1260 u26 26)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R Z5582 u26 26),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3108,Z6471,Z3108,Z3108⟩⟩,⟨⟨(R u106 Z501 106),(R Z4110 u120 120),(R Z7221 u82 82),(R u106 Z501 106)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4964 u87 87),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u110 Z2494 110),(R (R Z5804 u102 102) u120 120),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u127 Z3253 127),Z6662,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4405 u26 26),Z7486,(R u79 Z660 79)⟩,⟨Z1659,(R Z5103 u26 26),Z1659,Z1659⟩,⟨(R Z2669 u20 20),Z6006,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3465,Z6790,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,Z6959,(R u65 Z66 65)⟩,⟨(R u84 Z951 84),Z4714,Z7709,(R u84 Z951 84)⟩,⟨Z2007,(R Z5497 u87 87),Z2007,Z2007⟩,⟨(R u106 Z2994 106),(R Z6226 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3980 u72 72),Z7106,(R u15 Z320 15)⟩,⟨Z1315,(R (R Z4855 u72 72) u96 96),Z1315,Z1315⟩,⟨Z2229,(R Z5623 u102 102),Z2229,Z2229⟩,⟨(R u127 Z3152 127),Z6535,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4155 u102 102),(R Z7245 u82 82),(R u79 Z544 79)⟩,⟨Z1455,Z4985,Z1455,Z1455⟩,⟨(R u113 Z2529 113),(R Z5835 u120 120),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),(R Z6714 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4458 u120 120),Z7597,(R u110 Z710 110)⟩,⟨Z1785,(R Z5135 u120 120),Z1785,Z1785⟩,⟨(R u113 Z2743 113),Z6038,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3525,Z6821,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,Z6986,(R u65 Z127 65)⟩,⟨Z1038,(R Z4747 u72 72),Z7745,Z1038⟩,⟨(R u36 Z2036 36),(R Z5519 u26 26),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z3023 63),Z6282,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4030 u72 72),Z7129,(R u1 Z423 1)⟩,⟨Z1341,(R Z4890 u72 72),Z1341,Z1341⟩,⟨(R u44 Z2261 44),(R Z5678 u102 102),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3198 u46 46),Z6563,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4322 u87 87),(R Z7276 u82 82),(R u44 Z581 44)⟩,⟨Z1500,(R Z5021 u102 102),Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z5871,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,Z6736,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4518 u96 96) u102 102),Z7632,(R u79 Z742 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5170,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6091,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3582,Z6841,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3637,Z6872,(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R (R Z4610 u102 102) u120 120),Z7660,(R u15 Z765 15)⟩,⟨Z1897,(R (R Z5430 u26 26) u87 87),Z1897,Z1897⟩,⟨Z2912,Z6143,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z227 65),Z3849,Z7019,(R u65 Z227 65)⟩,⟨Z1142,(R (R Z4811 u72 72) u87 87),Z7800,Z1142⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u120 120),(R (R (R Z5556 u26 26) u102 102) u120 120),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u120 120),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u120 120)⟩,⟨Z3075,Z6422,Z3075,Z3075⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z4079 u96 96),(R Z7181 u82 82),(R (R Z485 u26 26) u42 42)⟩,⟨Z1390,Z4919,Z1390,Z1390⟩,⟨(R u110 (R u106 Z2393 106) 110),(R (R Z5747 u96 96) u120 120),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨(R u63 Z3234 63),Z6623,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4370 u26 26),Z7424,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5088 u26 26) u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),Z5987,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,(R Z6762 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R Z6907 u82 82),(R u1 Z37 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4680,Z7689,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z1937,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2956 113),(R Z6196 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3883,(R Z7052 u82 82),(R Z273 u22 22)⟩,⟨Z1265,(R (R Z4835 u72 72) u120 120),Z1265,Z1265⟩,⟨(R u106 Z2171 106),(R Z5586 u26 26),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3118 u108 108),Z6490,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u106 Z505 106),Z4120,(R Z7227 u82 82),(R u106 Z505 106)⟩,⟨(R u84 Z1428 84),(R (R Z4968 u26 26) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2510 49),(R Z5809 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z6670,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z677,(R Z4413 u26 26),Z7578,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5110 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6019,Z2700,Z2700⟩,⟨Z3491,Z6807,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z6970,Z88⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4726 u120 120),Z7716,(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2016,(R (R Z5503 u87 87) u120 120),Z2016,Z2016⟩,⟨(R u106 Z3001 106),Z6234,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z3995 u26 26) u72 72),Z7110,(R Z374 u24 24)⟩,⟨Z1321,(R (R Z4868 u72 72) u102 102),Z1321,Z1321⟩,⟨(R Z2237 u108 108),Z5648,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),Z6540,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4172,(R Z7251 u82 82),(R u79 Z555 79)⟩,⟨Z1470,Z4990,Z1470,Z1470⟩,⟨(R u113 Z2533 113),Z5855,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z6721,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4470 u96 96),Z7605,(R u110 Z716 110)⟩,⟨Z1810,(R Z5144 u96 96),Z1810,Z1810⟩,⟨Z2753,Z6054,Z2753,Z2753⟩,⟨Z3543,Z6827,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3794,Z6993,Z139⟩,⟨(R Z1048 u22 22),(R (R Z4753 u72 72) u87 87),Z7752,(R Z1048 u22 22)⟩,⟨Z2040,(R Z5526 u26 26),Z2040,Z2040⟩,⟨(R u63 Z3031 63),Z6310,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4038 u72 72) u120 120),Z7136,(R u65 Z434 65)⟩,⟨Z1349,(R (R Z4898 u72 72) u120 120),Z1349,Z1349⟩,⟨(R Z2317 u46 46),Z5704,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3202 u46 46),Z6579,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z593,(R (R Z4328 u87 87) u96 96),(R Z7291 u82 82),Z593⟩,⟨Z1516,(R (R Z5026 u102 102) u120 120),Z1516,Z1516⟩,⟨(R u49 Z2550 49),Z5951,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3343,Z6740,Z3343,Z3343⟩⟩,⟨⟨(R u79 Z746 79),(R Z4538 u96 96),Z7636,(R u79 Z746 79)⟩,⟨(R u36 Z1830 36),Z5181,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u63 Z2814 63),Z6098,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3594,Z6848,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,Z6883,(R u65 Z24 65)⟩,⟨(R u79 Z785 79),(R Z4615 u102 102),Z7666,(R u79 Z785 79)⟩,⟨(R Z1918 u102 102),(R (R Z5440 u87 87) u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2921 49),Z6159,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,Z7025,(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z4815 u26 26) u72 72) u96 96),Z7806,(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),(R Z5562 u26 26),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u44 Z3085 44),Z6450,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z491,(R Z4087 u102 102),(R Z7193 u82 82),Z491⟩,⟨Z1400,(R Z4954 u87 87),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5751 u96 96) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),Z6632,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4376 u26 26),Z7444,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5093 u87 87) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),Z5994,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z6778,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R Z6914 u82 82),(R u1 Z41 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4688,Z7695,(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1946 u46 46),(R (R Z5475 u87 87) u102 102),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2966,(R Z6203 u82 82),Z2966,Z2966⟩⟩,⟨⟨Z300,(R Z3895 u72 72),Z7070,Z300⟩,⟨Z1274,(R (R Z4840 u72 72) u102 102),Z1274,Z1274⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5597,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R Z3122 u108 108),Z6503,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z517 15),Z4138,(R Z7231 u82 82),(R u15 Z517 15)⟩,⟨(R u84 Z1435 84),(R Z4974 u26 26),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 Z2515 49),(R (R Z5814 u102 102) u120 120),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z6703,Z3264,Z3264⟩⟩,⟨⟨Z688,(R Z4419 u26 26),Z7586,Z688⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5114 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2718 49),Z6025,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3498,Z6811,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,Z6975,(R u1 Z102 1)⟩,⟨(R u84 Z1006 84),(R (R Z4737 u26 26) u72 72),Z7731,(R u84 Z1006 84)⟩,⟨Z2028,(R (R Z5507 u87 87) u120 120),Z2028,Z2028⟩,⟨Z3006,Z6251,Z3006,Z3006⟩⟩,⟨⟨(R Z378 u24 24),(R Z4002 u72 72),Z7116,(R Z378 u24 24)⟩,⟨Z1330,(R (R (R Z4873 u72 72) u102 102) u120 120),Z1330,Z1330⟩,⟨(R u44 (R u36 Z2247 36) 44),(R (R Z5654 u96 96) u102 102),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3177,Z6546,Z3177,Z3177⟩⟩,⟨⟨Z565,(R Z4180 u120 120),(R Z7257 u82 82),Z565⟩,⟨Z1480,Z5000,Z1480,Z1480⟩,⟨(R u113 Z2537 113),Z5859,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,Z6725,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),Z4490,Z7612,(R u15 Z728 15)⟩,⟨(R Z1815 u100 100),(R Z5157 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2767,Z6064,Z2767,Z2767⟩,⟨Z3559,Z6831,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3817,Z6999,(R u84 Z175 84)⟩,⟨(R u86 Z1059 86),(R (R Z4759 u72 72) u102 102),Z7766,(R u86 Z1059 86)⟩,⟨Z2044,(R Z5531 u26 26),Z2044,Z2044⟩,⟨(R u127 Z3045 127),Z6323,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4044 u72 72),Z7149,(R u65 Z447 65)⟩,⟨Z1356,(R (R Z4902 u72 72) u120 120),Z1356,Z1356⟩,⟨(R u110 Z2328 110),(R (R Z5719 u96 96) u102 102),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3212,Z6592,Z3212,Z3212⟩⟩,⟨⟨Z603,(R Z4348 u87 87),Z7322,Z603⟩,⟨(R (R Z1526 u22 22) u26 26),Z5043,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2570 113),Z5958,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3357,Z6746,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z751 79),(R Z4546 u96 96),Z7643,(R u79 Z751 79)⟩,⟨(R u36 Z1834 36),(R Z5190 u120 120),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2846 127),Z6106,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3601,Z6854,Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3616,Z6861,(R u1 Z8 1)⟩,⟨Z758,(R Z4592 u102 102),Z7650,Z758⟩,⟨Z1871,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1871,Z1871⟩,⟨Z2871,Z6130,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z200 1),Z3830,Z7006,(R u1 Z200 1)⟩,⟨(R u86 Z1111 86),(R (R Z4801 u72 72) u87 87),Z7776,(R u86 Z1111 86)⟩,⟨(R u36 Z2049 36),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z3057 127),Z6402,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R Z4062 u87 87),Z7160,Z459⟩,⟨Z1369,Z4909,Z1369,Z1369⟩,⟨(R u110 Z2377 110),(R (R Z5724 u96 96) u102 102),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3218,Z6603,Z3218,Z3218⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4357 u87 87) u120 120),Z7354,(R Z614 u108 108)⟩,⟨(R u86 Z1535 86),Z5049,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2594,(R Z5964 u82 82),Z2594,Z2594⟩,⟨Z3392,(R Z6752 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,Z6892,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4632,Z7675,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1925,(R Z5450 u87 87),Z1925,Z1925⟩,⟨(R u113 Z2940 113),(R Z6170 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z256,Z3875,(R Z7042 u82 82),Z256⟩,⟨(R Z1256 u26 26),(R (R (R Z4823 u26 26) u72 72) u120 120),Z7830,(R Z1256 u26 26)⟩,⟨(R u106 Z2112 106),(R (R Z5578 u26 26) u120 120),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3099,Z6456,Z3099,Z3099⟩⟩,⟨⟨(R u106 Z498 106),Z4104,(R Z7218 u82 82),(R u106 Z498 106)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z4961 u87 87),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5794 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z6650,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4398 u26 26),Z7465,(R u79 Z657 79)⟩,⟨Z1629,(R Z5100 u87 87),Z1629,Z1629⟩,⟨Z2645,Z6002,Z2645,Z2645⟩,⟨Z3462,Z6785,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,Z6922,(R u65 Z62 65)⟩,⟨Z937,Z4708,Z7702,Z937⟩,⟨Z2002,(R (R Z5480 u87 87) u102 102),Z2002,Z2002⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6222 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3974 u72 72),Z7099,(R u15 Z315 15)⟩,⟨Z1285,(R (R (R Z4850 u72 72) u96 96) u102 102),Z1285,Z1285⟩,⟨(R u44 Z2192 44),(R Z5607 u96 96),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u63 Z3137 63),Z6530,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4148 u96 96),(R Z7238 u82 82),(R u15 Z531 15)⟩,⟨Z1452,Z4979,Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z5826,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z6711,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4434 u102 102),Z7594,(R u110 Z704 110)⟩,⟨Z1765,(R Z5127 u96 96),Z1765,Z1765⟩,⟨(R u113 Z2733 113),Z6031,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3521,Z6818,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,Z6982,(R u65 Z117 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4743 u72 72),Z7740,(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2033,(R Z5516 u26 26),Z2033,Z2033⟩,⟨(R u106 Z3011 106),Z6262,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4020 u72 72),Z7125,(R u1 Z414 1)⟩,⟨(R Z1338 u82 82),(R (R Z4880 u72 72) u120 120),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u44 Z2252 44),(R Z5662 u96 96),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3190,Z6559,Z3190,Z3190⟩⟩,⟨⟨Z577,(R (R Z4314 u26 26) u87 87),(R Z7270 u82 82),Z577⟩,⟨Z1496,(R (R Z5009 u96 96) u120 120),Z1496,Z1496⟩,⟨(R u49 Z2543 49),(R Z5866 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,Z6732,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z737 15),(R Z4502 u120 120),Z7622,(R u15 Z737 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5163 u102 102),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R Z2779 u22 22),Z6078,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3577,Z6838,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3620,Z6867,(R u1 Z16 1)⟩,⟨(R u15 Z762 15),(R Z4604 u102 102),Z7657,(R u15 Z762 15)⟩,⟨Z1893,(R (R Z5427 u26 26) u87 87),Z1893,Z1893⟩,⟨(R Z2883 u24 24),Z6135,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z221 65),Z3845,Z7013,(R u65 Z221 65)⟩,⟨(R u86 Z1122 86),(R (R Z4808 u72 72) u87 87),Z7784,(R u86 Z1122 86)⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u102 102) u120 120),(R (R Z5553 u26 26) u102 102),(R (R (R (R Z2079 u72 72) u100 100) u102 102) u120 120),(R (R (R (R Z2079 u72 72) u100 100) u102 102) u120 120)⟩,⟨Z3068,Z6411,Z3068,Z3068⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4076,(R Z7176 u82 82),(R (R Z482 u26 26) u42 42)⟩,⟨Z1382,Z4916,Z1382,Z1382⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R Z5740 u96 96) u120 120),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u110 Z3222 110),Z6619,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z618,(R Z4364 u87 87),Z7413,Z618⟩,⟨(R Z1549 u96 96),(R Z5054 u120 120),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2598 49),Z5982,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3399,(R Z6756 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R Z6904 u82 82),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4648,Z7686,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1931,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1931,Z1931⟩,⟨(R u113 Z2952 113),(R Z6190 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3880,(R Z7046 u82 82),(R Z270 u22 22)⟩,⟨Z1261,(R (R Z4829 u72 72) u102 102),Z7841,Z1261⟩,⟨(R u110 (R u106 Z2168 106) 110),(R Z5583 u26 26),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3110,Z6482,Z3110,Z3110⟩⟩,⟨⟨Z502,(R Z4112 u120 120),(R Z7224 u82 82),Z502⟩,⟨(R u84 Z1422 84),(R Z4965 u87 87),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u110 Z2495 110),(R Z5805 u102 102),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u127 Z3254 127),Z6663,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,(R Z4408 u26 26),Z7567,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5104 u26 26) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2682 84),Z6007,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3467,Z6791,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3730,Z6960,(R u65 Z68 65)⟩,⟨(R u84 Z952 84),Z4716,Z7710,(R u84 Z952 84)⟩,⟨Z2009,(R Z5498 u87 87),Z2009,Z2009⟩,⟨Z2995,(R Z6227 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z3990 u72 72) u87 87),Z7107,(R u79 Z341 79)⟩,⟨Z1317,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1317,Z1317⟩,⟨Z2230,(R Z5624 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3154 127),Z6536,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4156 u102 102),(R Z7248 u82 82),(R u79 Z545 79)⟩,⟨Z1456,Z4987,Z1456,Z1456⟩,⟨(R u113 Z2530 113),(R Z5836 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z6718,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4460 u120 120),Z7599,(R u110 Z712 110)⟩,⟨Z1791,Z5136,Z1791,Z1791⟩,⟨(R u113 Z2744 113),Z6042,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,Z6822,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,Z6989,(R u65 Z128 65)⟩,⟨(R Z1044 u22 22),(R (R Z4748 u72 72) u120 120),Z7746,(R Z1044 u22 22)⟩,⟨(R u36 Z2037 36),(R Z5520 u26 26),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z3024 63),Z6286,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4032 u72 72),Z7130,(R u1 Z424 1)⟩,⟨Z1343,(R (R Z4891 u72 72) u120 120),Z1343,Z1343⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z5679 u102 102),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3199,Z6566,Z3199,Z3199⟩⟩,⟨⟨Z582,(R (R Z4325 u87 87) u96 96),(R Z7277 u82 82),Z582⟩,⟨Z1503,(R Z5023 u102 102),Z1503,Z1503⟩,⟨(R u49 Z2547 49),(R Z5872 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3335,Z6737,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4520 u96 96) u102 102),Z7633,(R u79 Z743 79)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5178,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2806,Z6092,Z2806,Z2806⟩,⟨Z3585,Z6845,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,Z6873,(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R (R Z4612 u102 102) u120 120),Z7661,(R u15 Z766 15)⟩,⟨Z1911,(R (R Z5432 u87 87) u96 96),Z1911,Z1911⟩,⟨(R u49 Z2914 49),Z6146,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3854,Z7020,(R u65 Z232 65)⟩,⟨Z1145,(R (R Z4812 u72 72) u87 87),Z7801,Z1145⟩,⟨Z2083,(R (R Z5557 u26 26) u102 102),Z2083,Z2083⟩,⟨Z3080,Z6426,Z3080,Z3080⟩⟩,⟨⟨Z486,(R Z4080 u96 96),(R Z7189 u82 82),Z486⟩,⟨Z1392,Z4920,Z1392,Z1392⟩,⟨(R u110 (R Z2398 u102 102) 110),(R Z5748 u96 96),(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u63 Z3235 63),Z6627,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4371 u26 26),Z7427,(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5089 u87 87),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z5990,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,(R Z6763 u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z6908 u82 82),(R u1 Z38 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4682 u120 120),Z7690,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z1940,(R (R Z5462 u87 87) u96 96),Z1940,Z1940⟩,⟨(R u113 Z2958 113),(R Z6198 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3884,Z7057,(R u86 Z281 86)⟩,⟨Z1267,(R Z4836 u72 72),Z1267,Z1267⟩,⟨(R u106 Z2172 106),(R Z5587 u96 96),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3119,Z6494,Z3119,Z3119⟩⟩,⟨⟨Z506,(R Z4130 u87 87),(R Z7228 u82 82),Z506⟩,⟨(R u84 Z1429 84),(R (R Z4970 u26 26) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2511 49),(R Z5810 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z6671,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z682,(R Z4415 u26 26),Z7579,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5111 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),Z6020,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,Z6808,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,Z6972,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4732,Z7717,(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2024,(R Z5504 u87 87),Z2024,Z2024⟩,⟨(R u106 Z3003 106),Z6242,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z375,(R (R Z3996 u26 26) u72 72),Z7111,Z375⟩,⟨Z1324,(R (R Z4870 u72 72) u102 102),Z1324,Z1324⟩,⟨(R Z2238 u108 108),(R Z5650 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3165 127),Z6541,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4174,(R Z7254 u82 82),(R u79 Z556 79)⟩,⟨Z1471,(R Z4991 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2534 113),Z5856,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3296 127),Z6722,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u110 Z717 110),(R Z4472 u96 96),Z7606,(R u110 Z717 110)⟩,⟨(R Z1812 u100 100),(R (R Z5145 u96 96) u120 120),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2755,Z6058,Z2755,Z2755⟩,⟨Z3553,Z6828,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3810,Z6994,Z141⟩,⟨Z1049,(R (R Z4754 u26 26) u72 72),Z7753,Z1049⟩,⟨(R u36 Z2041 36),(R Z5528 u26 26),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u63 Z3035 63),Z6311,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4039 u72 72) u120 120),Z7138,(R u65 Z437 65)⟩,⟨Z1350,(R Z4899 u72 72),Z1350,Z1350⟩,⟨(R Z2318 u46 46),(R Z5706 u120 120),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3208,Z6589,Z3208,Z3208⟩⟩,⟨⟨Z594,(R (R Z4334 u87 87) u102 102),(R Z7292 u82 82),Z594⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5027 u102 102),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2551 49),Z5954,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3345,Z6741,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z747 79),(R Z4540 u96 96),Z7640,(R u79 Z747 79)⟩,⟨(R u36 Z1831 36),(R Z5184 u120 120),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2815 63),Z6099,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3595,Z6849,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R Z6884 u82 82),(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R Z4616 u102 102),Z7667,(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),(R Z5441 u87 87),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2927 49),Z6160,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,Z7034,(R u65 Z239 65)⟩,⟨Z1235,(R (R (R Z4817 u26 26) u72 72) u102 102),Z7815,Z1235⟩,⟨(R Z2105 u42 42),(R (R Z5563 u26 26) u120 120),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,Z6451,Z3086,Z3086⟩⟩,⟨⟨(R u106 Z492 106),(R Z4088 u102 102),(R Z7195 u82 82),(R u106 Z492 106)⟩,⟨Z1401,(R (R Z4955 u87 87) u96 96),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5752 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z6642,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4378 u26 26) u96 96),Z7446,(R u79 Z645 79)⟩,⟨Z1618,(R Z5096 u87 87),Z1618,Z1618⟩,⟨(R u113 Z2633 113),Z5995,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3455,Z6781,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R Z6915 u82 82),(R u1 Z42 1)⟩,⟨Z917,Z4692,Z7696,Z917⟩,⟨(R Z1950 u46 46),(R (R Z5476 u87 87) u102 102),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2976,(R Z6206 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u15 Z305 15),(R Z3915 u87 87),Z7072,(R u15 Z305 15)⟩,⟨Z1277,(R Z4845 u72 72),Z1277,Z1277⟩,⟨(R u106 Z2182 106),(R (R Z5599 u96 96) u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z3123 u108 108),Z6507,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4140,(R Z7232 u82 82),(R u15 Z518 15)⟩,⟨Z1436,(R Z4975 u26 26),Z1436,Z1436⟩,⟨(R u49 Z2518 49),(R (R Z5815 u102 102) u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),Z6704,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4420 u26 26),Z7588,(R Z693 u46 46)⟩,⟨Z1712,Z5115,Z1712,Z1712⟩,⟨(R u49 Z2719 49),Z6026,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,Z6812,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,Z6976,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z4738 u72 72),Z7733,(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2029,(R Z5508 u87 87),Z2029,Z2029⟩,⟨(R u106 Z3007 106),Z6254,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4006 u72 72) u96 96),Z7118,(R Z379 u24 24)⟩,⟨Z1333,(R (R Z4874 u72 72) u102 102),Z1333,Z1333⟩,⟨(R u44 Z2248 44),(R Z5658 u96 96),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3182,Z6547,Z3182,Z3182⟩⟩,⟨⟨Z567,Z4182,(R Z7258 u82 82),Z567⟩,⟨Z1490,Z5001,Z1490,Z1490⟩,⟨(R u113 Z2538 113),(R Z5860 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,Z6728,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),Z4492,Z7615,(R u15 Z730 15)⟩,⟨(R u36 Z1819 36),(R Z5159 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2775 u22 22),Z6067,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3560,Z6832,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3823,Z7000,(R u84 Z181 84)⟩,⟨(R Z1075 u87 87),(R Z4764 u72 72),Z7767,(R Z1075 u87 87)⟩,⟨Z2045,(R (R (R Z5533 u26 26) u96 96) u102 102),Z2045,Z2045⟩,⟨(R u127 Z3049 127),Z6338,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4046 u72 72),Z7151,(R u65 Z449 65)⟩,⟨Z1357,(R Z4903 u72 72),Z1357,Z1357⟩,⟨(R u110 Z2329 110),(R (R Z5720 u96 96) u102 102),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u110 Z3213 110),Z6595,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z605,(R Z4350 u87 87),Z7331,Z605⟩,⟨(R u86 Z1531 86),(R Z5044 u120 120),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2572 113),Z5959,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,Z6747,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z752 79),(R Z4548 u96 96),Z7644,(R u79 Z752 79)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5191 u120 120),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u127 Z2849 127),Z6110,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3602,Z6855,Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3617,Z6862,(R u1 Z9 1)⟩,⟨(R u15 Z759 15),(R Z4597 u102 102),Z7651,(R u15 Z759 15)⟩,⟨Z1873,(R (R (R Z5422 u26 26) u87 87) u102 102),Z1873,Z1873⟩,⟨Z2880,Z6131,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z201 1),Z3831,Z7007,(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4802 u72 72) u87 87) u96 96),Z7779,(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2050,(R (R Z5540 u26 26) u96 96),Z2050,Z2050⟩,⟨(R u127 Z3061 127),Z6406,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z460,(R Z4064 u87 87),Z7170,Z460⟩,⟨Z1370,(R Z4910 u96 96),Z1370,Z1370⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R Z5729 u96 96) u120 120),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u110 Z3219 110),Z6604,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4358 u87 87) u120 120),Z7355,(R Z615 u108 108)⟩,⟨(R u86 Z1543 86),(R Z5051 u120 120),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2595 49),Z5966,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3394,(R Z6753 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,Z6894,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4636,Z7676,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1927,(R (R Z5451 u87 87) u120 120),Z1927,Z1927⟩,⟨(R u113 Z2943 113),(R Z6174 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z258,Z3877,(R Z7043 u82 82),Z258⟩,⟨(R Z1257 u26 26),(R (R Z4824 u26 26) u72 72),Z7831,(R Z1257 u26 26)⟩,⟨(R u106 Z2116 106),(R Z5579 u26 26),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3101,Z6463,Z3101,Z3101⟩⟩,⟨⟨Z499,Z4106,(R Z7219 u82 82),Z499⟩,⟨(R Z1417 u26 26),(R Z4962 u87 87),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨Z2454,(R Z5802 u102 102),Z2454,Z2454⟩,⟨(R u127 Z3251 127),Z6651,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4400 u26 26),Z7471,(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R Z5101 u87 87),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,Z6003,Z2647,Z2647⟩,⟨Z3463,Z6786,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,Z6925,(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R Z4710 u120 120),Z7705,(R Z940 u20 20)⟩,⟨Z2004,(R Z5495 u87 87),Z2004,Z2004⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6223 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3976 u72 72),Z7100,(R u15 Z317 15)⟩,⟨Z1286,(R (R Z4851 u72 72) u96 96),Z1286,Z1286⟩,⟨(R u44 Z2193 44),(R Z5621 u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u63 Z3140 63),Z6531,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4153 u102 102),(R Z7240 u82 82),(R u79 Z539 79)⟩,⟨Z1453,(R Z4980 u96 96),Z1453,Z1453⟩,⟨(R u113 Z2527 113),(R Z5832 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),Z6712,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4436 u102 102),Z7595,(R u110 Z706 110)⟩,⟨(R u36 Z1770 36),(R Z5129 u102 102),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2738 113),(R Z6034 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3522,Z6819,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,Z6983,(R u65 Z118 65)⟩,⟨Z1023,(R Z4745 u72 72),Z7741,Z1023⟩,⟨Z2034,(R Z5517 u26 26),Z2034,Z2034⟩,⟨Z3013,Z6270,Z3013,Z3013⟩⟩,⟨⟨(R u1 Z415 1),(R Z4026 u72 72),Z7126,(R u1 Z415 1)⟩,⟨(R Z1339 u82 82),(R Z4881 u72 72),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z5676 u102 102),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3192,Z6560,Z3192,Z3192⟩⟩,⟨⟨Z579,(R Z4318 u87 87),(R Z7272 u82 82),Z579⟩,⟨Z1497,(R Z5010 u96 96),Z1497,Z1497⟩,⟨(R u49 Z2544 49),Z5868,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,Z6733,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z739 15),Z4506,Z7630,(R u15 Z739 15)⟩,⟨(R u36 Z1824 36),(R Z5164 u102 102),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u86 Z2788 86),Z6079,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3578,Z6839,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z6868,(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R Z4606 u102 102),Z7658,(R u15 Z763 15)⟩,⟨Z1894,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1894,Z1894⟩,⟨(R Z2884 u24 24),Z6138,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),Z3847,Z7014,(R u65 Z225 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4809 u72 72) u87 87),Z7794,(R u86 (R Z1127 u82 82) 86)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R Z5554 u26 26) u102 102),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨Z3071,Z6412,Z3071,Z3071⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R Z4077 u96 96),(R Z7177 u82 82),(R (R Z483 u26 26) u42 42)⟩,⟨Z1388,Z4917,Z1388,Z1388⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z5741 u96 96),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u110 Z3223 110),Z6620,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4366 u87 87),Z7422,(R u15 Z619 15)⟩,⟨Z1553,(R Z5055 u120 120),Z1553,Z1553⟩,⟨(R u49 Z2609 49),Z5983,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3405,(R Z6757 u82 82),Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R Z6905 u82 82),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4676,Z7687,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,(R (R Z5458 u87 87) u96 96),Z1934,Z1934⟩,⟨(R u113 Z2953 113),(R Z6194 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3881,(R Z7050 u82 82),(R Z271 u22 22)⟩,⟨Z1262,(R Z4830 u72 72),Z7842,Z1262⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R Z5584 u26 26) u120 120),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3112,Z6483,Z3112,Z3112⟩⟩,⟨⟨(R u106 Z503 106),Z4114,(R Z7225 u82 82),(R u106 Z503 106)⟩,⟨Z1423,(R Z4966 u26 26),Z1423,Z1423⟩,⟨Z2500,(R Z5807 u102 102),Z2500,Z2500⟩,⟨(R u127 Z3256 127),Z6664,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,(R (R Z4410 u26 26) u120 120),Z7568,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5106 u26 26) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2688 84),Z6017,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3488,Z6792,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3732,Z6961,(R u65 Z70 65)⟩,⟨(R Z969 u87 87),Z4720,Z7712,(R Z969 u87 87)⟩,⟨Z2010,(R Z5501 u87 87),Z2010,Z2010⟩,⟨(R u106 Z2997 106),(R Z6230 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3992 u72 72) u87 87),Z7108,(R u79 Z344 79)⟩,⟨Z1318,(R (R Z4857 u72 72) u96 96),Z1318,Z1318⟩,⟨Z2235,(R Z5640 u120 120),Z2235,Z2235⟩,⟨(R u127 Z3162 127),Z6538,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4160,(R Z7249 u82 82),(R u79 Z550 79)⟩,⟨Z1464,(R Z4988 u120 120),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z5853,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z6719,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z714,Z4464,Z7602,Z714⟩,⟨Z1808,(R (R Z5139 u96 96) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2745 113),Z6043,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3540,Z6823,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,Z6990,(R u65 Z129 65)⟩,⟨(R Z1045 u22 22),(R Z4749 u72 72),Z7748,(R Z1045 u22 22)⟩,⟨Z2038,(R (R Z5521 u26 26) u96 96),Z2038,Z2038⟩,⟨(R u63 Z3025 63),Z6290,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4034 u72 72),Z7131,(R u1 Z426 1)⟩,⟨Z1344,(R Z4892 u72 72),Z1344,Z1344⟩,⟨(R u44 (R Z2265 u42 42) 44),Z5696,(R u44 (R Z2265 u42 42) 44),(R u44 (R Z2265 u42 42) 44)⟩,⟨(R Z3200 u46 46),Z6567,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4326 u87 87) u96 96),(R Z7280 u82 82),(R u44 Z585 44)⟩,⟨Z1504,(R Z5024 u102 102),Z1504,Z1504⟩,⟨(R u49 Z2548 49),Z5891,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3341,Z6738,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z744 79),(R Z4530 u96 96),Z7634,(R u79 Z744 79)⟩,⟨(R u36 Z1828 36),Z5179,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u63 Z2808 63),Z6094,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3589,Z6846,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,Z6881,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R Z4613 u102 102),Z7664,(R u15 Z767 15)⟩,⟨Z1912,(R (R Z5434 u87 87) u102 102),Z1912,Z1912⟩,⟨(R u49 Z2917 49),Z6147,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3860,Z7021,(R u65 Z233 65)⟩,⟨(R Z1151 u24 24),(R (R Z4813 u26 26) u72 72),Z7802,(R Z1151 u24 24)⟩,⟨Z2096,(R (R Z5558 u26 26) u102 102),Z2096,Z2096⟩,⟨(R u44 Z3083 44),Z6438,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨Z488,(R Z4085 u102 102),(R Z7191 u82 82),Z488⟩,⟨Z1393,(R (R Z4952 u26 26) u87 87),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5749 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3238 63),Z6628,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4374 u26 26),Z7431,(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5090 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),Z5991,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z6769,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R Z6909 u82 82),(R u1 Z39 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4684 u120 120),Z7691,(R (R Z887 u20 20) u22 22)⟩,⟨Z1943,(R (R Z5463 u87 87) u96 96),Z1943,Z1943⟩,⟨Z2961,(R Z6199 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u86 Z290 86),Z3885,Z7058,(R u86 Z290 86)⟩,⟨Z1268,(R Z4837 u72 72),Z1268,Z1268⟩,⟨(R u110 (R u106 Z2179 106) 110),(R Z5589 u102 102),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R Z3120 u108 108),Z6495,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z512,(R Z4134 u26 26),(R Z7229 u82 82),Z512⟩,⟨Z1430,(R Z4971 u26 26),Z1430,Z1430⟩,⟨(R u49 Z2512 49),(R (R Z5811 u102 102) u120 120),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3261 127),Z6672,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z683,(R Z4417 u26 26),Z7581,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5112 u26 26) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),Z6022,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,Z6809,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,Z6973,(R u1 Z92 1)⟩,⟨(R u84 Z1004 84),(R Z4733 u72 72),Z7720,(R u84 Z1004 84)⟩,⟨Z2025,(R Z5505 u87 87),Z2025,Z2025⟩,⟨Z3004,Z6246,Z3004,Z3004⟩⟩,⟨⟨(R Z376 u24 24),(R Z3998 u72 72),Z7112,(R Z376 u24 24)⟩,⟨Z1326,(R (R Z4871 u72 72) u102 102),Z1326,Z1326⟩,⟨(R Z2240 u108 108),(R Z5651 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3166 127),Z6543,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4176,(R Z7255 u82 82),(R u79 Z557 79)⟩,⟨Z1478,(R Z4993 u102 102),Z1478,Z1478⟩,⟨(R u113 Z2535 113),(R Z5857 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6723,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z718,(R Z4478 u102 102),Z7609,Z718⟩,⟨(R Z1813 u100 100),(R Z5146 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2761,Z6062,Z2761,Z2761⟩,⟨Z3555,Z6829,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3813,Z6995,(R u36 Z159 36)⟩,⟨(R u86 Z1057 86),(R Z4756 u72 72),Z7756,(R u86 Z1057 86)⟩,⟨(R u36 Z2042 36),(R (R Z5529 u26 26) u120 120),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3036 63),Z6312,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4040 u72 72) u120 120),Z7142,(R u65 Z440 65)⟩,⟨Z1351,(R Z4900 u72 72),Z1351,Z1351⟩,⟨(R Z2319 u46 46),Z5707,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u110 Z3209 110),Z6590,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z599,(R (R Z4336 u87 87) u102 102),Z7297,Z599⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5028 u102 102),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2568 113),Z5955,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3347,Z6742,Z3347,Z3347⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4542 u96 96) u120 120),Z7641,(R u79 Z748 79)⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5188,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u63 Z2824 63),(R Z6102 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3596,Z6850,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,Z6889,(R u65 Z26 65)⟩,⟨(R u79 Z791 79),(R Z4618 u102 102),Z7670,(R u79 Z791 79)⟩,⟨(R Z1920 u102 102),(R Z5442 u87 87),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2929 49),Z6162,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z244,Z3868,Z7035,Z244⟩,⟨Z1247,(R (R Z4818 u26 26) u72 72),Z7816,Z1247⟩,⟨(R Z2107 u42 42),(R Z5573 u26 26),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u44 Z3087 44),Z6453,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u106 Z495 106),Z4092,(R Z7201 u82 82),(R u106 Z495 106)⟩,⟨Z1404,(R (R Z4957 u87 87) u102 102),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5790 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),Z6643,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4379 u26 26) u96 96),Z7447,(R u79 Z646 79)⟩,⟨Z1619,(R Z5097 u87 87),Z1619,Z1619⟩,⟨(R u113 Z2634 113),Z5996,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z6782,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R Z6916 u82 82),(R u1 Z43 1)⟩,⟨Z934,Z4696,Z7697,Z934⟩,⟨Z1977,(R (R Z5477 u87 87) u102 102),Z1977,Z1977⟩,⟨(R Z2986 u42 42),(R Z6207 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3918 u26 26),Z7079,(R u15 Z308 15)⟩,⟨Z1280,(R (R Z4846 u72 72) u120 120),Z1280,Z1280⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5604 u96 96),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3124,Z6511,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),Z4142,(R Z7235 u82 82),(R u15 Z519 15)⟩,⟨(R u84 Z1440 84),(R (R Z4976 u26 26) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2521 49),(R Z5816 u102 102),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3266 63),Z6706,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z694 u46 46),Z4422,Z7589,(R Z694 u46 46)⟩,⟨(R Z1737 u42 42),(R Z5116 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2727 113),Z6027,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3501,Z6815,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z113,Z3759,Z6979,Z113⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4739 u72 72),Z7734,(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2030,(R Z5509 u26 26),Z2030,Z2030⟩,⟨(R u106 Z3008 106),Z6255,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z406,(R (R Z4008 u72 72) u96 96),Z7119,Z406⟩,⟨(R Z1335 u82 82),(R (R Z4875 u72 72) u102 102),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u44 Z2249 44),(R Z5659 u96 96),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3184,Z6548,Z3184,Z3184⟩⟩,⟨⟨Z568,Z4184,(R Z7262 u82 82),Z568⟩,⟨Z1491,(R (R Z5003 u96 96) u102 102),Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R Z5861 u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,Z6729,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z731 15),Z4496,Z7617,(R u15 Z731 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5160 u102 102),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R Z2776 u22 22),Z6070,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3561,Z6833,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3826,Z7001,(R (R Z189 u72 72) u100 100)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4766 u72 72),Z7768,(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2046,(R (R Z5536 u26 26) u96 96),Z2046,Z2046⟩,⟨(R u127 Z3050 127),Z6339,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4048 u72 72),Z7155,(R u65 Z450 65)⟩,⟨Z1361,(R Z4906 u87 87),Z1361,Z1361⟩,⟨(R u110 Z2330 110),(R (R Z5721 u96 96) u102 102),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3214,Z6598,Z3214,Z3214⟩⟩,⟨⟨Z608,(R Z4352 u87 87),Z7332,Z608⟩,⟨Z1532,Z5045,Z1532,Z1532⟩,⟨(R u113 Z2573 113),Z5960,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,(R Z6748 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z753 79),(R Z4550 u96 96),Z7645,(R u79 Z753 79)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5192,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R (R Z2855 u87 87) u120 120),Z6118,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3613,Z6856,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35709 ok35709)
