import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s34188 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 738667310608580620) (lf 57349)) (node (lf 8633913990596238000266) (lf 1116985074618007568) (lf 9002857882564526833714) (lf 8633913990596238000266)) (node (lf 131405666967755) (lf 7379481350381815316524) (lf 131405666967755) (lf 131405666967755)) (node (lf 108807751488355205487591464) (lf 9150593980134220103758) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10470137994) (lf 3440975) (lf 9002749779680795328532) (lf 10470137994)) (node (lf 102816619585683) (lf 138546787221520) (lf 8560280143281303289912) (lf 102816619585683)) (node (lf 1089990970819895442) (lf 8265123224305089069100) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 111225898279995991999184976) (lf 738671709124853780) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1269787) (lf 3424627) (lf 6789149506826970382372) (lf 1269787)) (node (lf 33539064487979) (lf 1116978477548339228) (lf 9003002014245277368400) (lf 33539064487979)) (node (lf 138003407855819) (lf 954873077803057204) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130743) (lf 936842187357421610) (lf 16712130743) (lf 16712130743))) (node (node (lf 1400995) (lf 1008900880973791267) (lf 990882085223497764) (lf 1400995)) (node (lf 98531217821735768159698950) (lf 819747494782468136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106390194929471084095537184) (lf 1080973869248512072) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445872513900345000124) (lf 1098989367538212938) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 89070240874630) (lf 3309863) (lf 8117369110137863028748) (lf 89070240874630)) (node (lf 4094009357) (lf 95661001654288) (lf 8117504239017405317170) (lf 4094009357)) (node (lf 44535523155985) (lf 1080958476085526572) (lf 44535523155985) (lf 44535523155985)) (node (lf 8255283307) (lf 8265123247394833252438) (lf 8255283307) (lf 8255283307))) (node (node (lf 1140973581) (lf 3424597) (lf 8117369114535909539860) (lf 1140973581)) (node (lf 64324987412501) (lf 1135024762163740688) (lf 8560226102284798001212) (lf 64324987412501)) (node (lf 134705007206611) (lf 1135002771930906670) (lf 134705007206611) (lf 134705007206611)) (node (lf 7718199347) (lf 81370236518420) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286173) (lf 3219847) (lf 8117333094534983532580) (lf 1286173)) (node (lf 1126002723126591642) (lf 9298059818845317169180) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 51133398229021) (lf 1008922871206674484) (lf 51133398229021) (lf 51133398229021)) (node (lf 66527500640313) (lf 1098976173398679602) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 56628540153895) (lf 116553870237748) (lf 828753598149492774) (lf 56628540153895)) (node (lf 1477237858288402505) (lf 8855256902879259574312) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 1925349) (lf 8265123239698251857992) (lf 1925349) (lf 1925349)) (node (lf 2056431) (lf 990907373118521426) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 7674737324360576057356) (lf 13356032135)) (node (lf 103365704188044) (lf 5100699664) (lf 7674692312553558081592) (lf 103365704188044)) (node (lf 62128917192721) (lf 9150422824656682041388) (lf 62128917192721) (lf 62128917192721)) (node (lf 68726792233005) (lf 9298240000213807661152) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7748434236364146507923) (lf 3293533) (lf 7674692292762348781588) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 8264898035527627112476) (lf 8560199086184591867974) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 1116988373153185838) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867093) (lf 891802892548751396) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 121506572181645) (lf 94568939094032) (lf 7453313358275015016484) (lf 121506572181645)) (node (lf 16980091037) (lf 9298122869240100470812) (lf 16980091037) (lf 16980091037)) (node (lf 105181121531399715324264476) (lf 837769591349788726) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 8389615731) (lf 990895278490615868) (lf 8389615731) (lf 8389615731))) (node (node (lf 31338833174565) (lf 138546787221539) (lf 7674647268860702900266) (lf 31338833174565)) (node (lf 99740291233317385855918146) (lf 927833887450169384) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16443580645) (lf 963886874261880908) (lf 16443580645) (lf 16443580645)) (node (lf 2105597) (lf 1044956066809110620) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13624270987) (lf 3211591) (lf 990868891083964428) (lf 13624270987)) (node (lf 3154485265) (lf 954865381221548048) (lf 909828287046959160) (lf 3154485265)) (node (lf 50033618214931) (lf 1116987273641558060) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194287) (lf 909804096918732812) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 3178857) (lf 8117504222524730900500) (lf 1237015)) (node (lf 31339772813353) (lf 783712100559470620) (lf 111057922883658) (lf 31339772813353)) (node (lf 66526963769417) (lf 900819985864507444) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298276040563618513108) (lf 1099000915631702052) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269911) (lf 1080953531236483100) (lf 891802893421166628) (lf 1269911)) (node (lf 15302557896) (lf 8043555127638289121320) (lf 15302557896) (lf 15302557896)) (node (lf 1135030266232471708) (lf 8265042167208377647162) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727329366109) (lf 108858899685446) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15637749925) (lf 900805692213133328) (lf 8560235099588448108586) (lf 15637749925)) (node (lf 59929625469003) (lf 8855401018067335692328) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911047) (lf 1117015860944044108) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 6936642381429482881036) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548869) (lf 3359007) (lf 9002749775282748817420) (lf 548869)) (node (lf 4094009387) (lf 819749693805658128) (lf 8117459203021131530290) (lf 4094009387)) (node (lf 131405532717255) (lf 7895990184446622285868) (lf 131405532717255) (lf 131405532717255)) (node (lf 136904835899593) (lf 8265105231896812109908) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1171471) (lf 3211601) (lf 747678909252026388) (lf 1171471)) (node (lf 1089971177395601554) (lf 1080977167783411728) (lf 9003056044246666379320) (lf 1089971177395601554)) (node (lf 64327403610195) (lf 9150593961442522431532) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507124957392) (lf 1004396185324437524) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3959644171) (lf 3228021) (lf 7674593222366639472676) (lf 3959644171)) (node (lf 94905178124558541550600218) (lf 8855256896282189807644) (lf 990907372917162066) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 1117002666804314164) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781943) (lf 1098971775352168490) (lf 16577781943) (lf 16577781943))) (node (node (lf 88253503491431971867082756) (lf 1080958476085649452) (lf 1098968476817391652) (lf 88253503491431971867082756)) (node (lf 1035945575865450695) (lf 954855485616848936) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 140752589668572) (lf 8265069196502723313736) (lf 140752589668572) (lf 140752589668572)) (node (lf 1056891) (lf 114355585351760) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1105927) (lf 3309867) (lf 7674674273965792755724) (lf 1105927)) (node (lf 59927477723173) (lf 95662612267024) (lf 945853784188928050) (lf 59927477723173)) (node (lf 62128917192783) (lf 7379517379178834346028) (lf 62128917192783) (lf 62128917192783)) (node (lf 7181262891) (lf 8855446079352376918102) (lf 7181262891) (lf 7181262891))) (node (node (lf 3422724115) (lf 3490135) (lf 6936804515414115024916) (lf 3422724115)) (node (lf 31339638464533) (lf 1117015860944044048) (lf 8560235109484052758588) (lf 31339638464533)) (node (lf 134704470319253) (lf 7379535394676855488558) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 1044916484390510612) (lf 16443662547) (lf 16443662547))) (node (node (lf 51129237020685) (lf 3441021) (lf 6936777502612443775012) (lf 51129237020685)) (node (lf 68723570860085) (lf 981870486714155036) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767837) (lf 1080981565829988404) (lf 53332555767837) (lf 53332555767837)) (node (lf 113643491687329514818043960) (lf 936849882932043832) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 100617059377319) (lf 136350381572148) (lf 8560199068592405823526) (lf 100617059377319)) (node (lf 14027399367) (lf 7896044225443127574568) (lf 14027399367) (lf 14027399367)) (node (lf 1990887) (lf 9150593976835685220424) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 115455969452114) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13423149190) (lf 3506487) (lf 8560199054298754662412) (lf 13423149190)) (node (lf 7449468967) (lf 119852807651344) (lf 846777892263657528) (lf 7449468967)) (node (lf 132505178595529) (lf 7896107278036934131756) (lf 132505178595529) (lf 132505178595529)) (node (lf 110016824881924623630434348) (lf 122609103093823) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 29139004465157) (lf 3408225) (lf 8560136008302017871892) (lf 29139004465157)) (node (lf 93696104730989123407757334) (lf 6420241642551826022428) (lf 9002947965552190685254) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 9150539919346505515054) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68727329169461) (lf 936838888822538276) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 990878240020267148) (lf 100066497314832) (lf 8117396144929766834212) (lf 990878240020267148)) (node (lf 516151) (lf 9298167905236374257692) (lf 516151) (lf 516151)) (node (lf 139103053766869) (lf 8855337975369133785142) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255332443) (lf 909835982755938374) (lf 8255332443) (lf 8255332443))) (node (node (lf 57728185999399) (lf 1080980466318344227) (lf 7674674290458467172394) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 1080956277062467624) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16443547813) (lf 1117009263874179148) (lf 16443547813) (lf 16443547813)) (node (lf 17248952545) (lf 1098999263142862940) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1155085) (lf 3375433) (lf 1098955282677858316) (lf 1155085)) (node (lf 7583686673) (lf 927851479636181008) (lf 8117504242315940200504) (lf 7583686673)) (node (lf 102158438020455122562727954) (lf 8855364991469339918380) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040911023) (lf 945832893937762316) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237139) (lf 3309929) (lf 8560235087493820203028) (lf 1237139)) (node (lf 11511308765289750364200) (lf 8264925057125391384604) (lf 1098989367538319434) (lf 11511308765289750364200)) (node (lf 12691900403601495457864) (lf 981884780365135924) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1135041812513980628) (lf 1004411579695415334) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1826967) (lf 783718705078321192) (lf 936838888352776228) (lf 1826967)) (node (lf 1867988) (lf 9297933724652820332584) (lf 1867988) (lf 1867988)) (node (lf 778327) (lf 981886979388571706) (lf 778327) (lf 778327)) (node (lf 114852675792889672658419804) (lf 936859779543466058) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 32438747504683) (lf 774711497837576208) (lf 9003001993354556440618) (lf 32438747504683)) (node (lf 51132727140365) (lf 8855419032465845207080) (lf 51132727140365) (lf 51132727140365)) (node (lf 15503777959) (lf 1135043453861691468) (lf 15503777959) (lf 15503777959)) (node (lf 3375377) (lf 666609716570521612) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 286739) (lf 3178789) (lf 8560036924712169029644) (lf 286739)) (node (lf 24741897609229) (lf 927836086473162768) (lf 7674755359649806499890) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 9150368781461153497132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052579048063176) (lf 9150566961834990714964) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5301723147) (lf 3342673) (lf 9002776801278559600660) (lf 5301723147)) (node (lf 31339638579237) (lf 1008922871206674448) (lf 8560181066288524214332) (lf 31339638579237)) (node (lf 64327135158293) (lf 9298276000423524368428) (lf 64327135158293) (lf 64327135158293)) (node (lf 1990771) (lf 891794096455729172) (lf 1990771) (lf 1990771))) (node (node (lf 12550643867) (lf 3252619) (lf 8560036937906308562980) (lf 12550643867)) (node (lf 103916399583387) (lf 9150422815860589019164) (lf 120953527566424) (lf 103916399583387)) (node (lf 53332555817045) (lf 123151745384500) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528440295513) (lf 1004418177570586674) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 88255274414894044026257412) (lf 95668450983982) (lf 801732000385220646) (lf 88255274414894044026257412)) (node (lf 1035945575865442438) (lf 1080956277062271016) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 876645) (lf 8265096218100487585864) (lf 876645) (lf 876645)) (node (lf 1007679) (lf 1044949469739343952) (lf 1007679) (lf 1007679)))) (node (node (node (lf 9666409167489918418951) (lf 3211569) (lf 8560117989505461846028) (lf 9666409167489918418951)) (node (lf 95119232770189) (lf 981880382318559248) (lf 990889780731117618) (lf 95119232770189)) (node (lf 62127843418185) (lf 8264961094718503436332) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846250155) (lf 9298239994716249522262) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403094675) (lf 3293529) (lf 7748461254658811691028) (lf 10403094675)) (node (lf 64325524299813) (lf 6346436651858344083484) (lf 103361341489212) (lf 64325524299813)) (node (lf 16443416725) (lf 8855274920576303972398) (lf 16443416725) (lf 16443416725)) (node (lf 16846315731) (lf 1098959680724262932) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736280084) (lf 3383707) (lf 7748434241857140441124) (lf 85837127663781805736280084)) (node (lf 68723570810925) (lf 1134992876326453276) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718556749) (lf 1135026961187029044) (lf 68725718556749) (lf 68725718556749)) (node (lf 141303956283577) (lf 1098979471933562936) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 100617059360903) (lf 109962102145096) (lf 8560235097389424853030) (lf 100617059360903)) (node (lf 1908937) (lf 9297996775047603634216) (lf 1908937) (lf 1908937)) (node (lf 1089999768121016482) (lf 9298276015816687157320) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 8658067569) (lf 120952655151192) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 5033271307) (lf 3359035) (lf 8560226075896518934540) (lf 5033271307)) (node (lf 131403384971407) (lf 138546787024912) (lf 891813887195267128) (lf 131403384971407)) (node (lf 123159329751240) (lf 9150485875051465343020) (lf 123159329751240) (lf 123159329751240)) (node (lf 7584211051) (lf 1004392886252634124) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182981059645553156114) (lf 3514795) (lf 8560181044298291658772) (lf 10182981059645553156114)) (node (lf 101717107859607) (lf 774704902915325980) (lf 936859779073704010) (lf 101717107859607)) (node (lf 48934106603593) (lf 9150566940944269787182) (lf 48934106603593) (lf 48934106603593)) (node (lf 112434676543674628493180980) (lf 90166329540644) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 270363) (lf 113260637044752) (lf 7453331372673524531236) (lf 270363)) (node (lf 17181409464) (lf 774711498374479912) (lf 17181409464) (lf 17181409464)) (node (lf 123709890928797) (lf 1080963973643862070) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846315739) (lf 945864779774967878) (lf 16846315739) (lf 16846315739))) (node (node (lf 7046897705) (lf 1080987066810892384) (lf 7453331375972059414570) (lf 7046897705)) (node (lf 128657491869899) (lf 8265069178910537269288) (lf 128657491869899) (lf 128657491869899)) (node (lf 7986815079) (lf 1080981565829988428) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 1099005860212703327) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42333143965709) (lf 3195211) (lf 6789140490831622602772) (lf 42333143965709)) (node (lf 7583637521) (lf 1117002666804314128) (lf 945857082723811384) (lf 7583637521)) (node (lf 118211795902611) (lf 8855392013067104190508) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129856946281) (lf 990868890211549196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642899) (lf 3244397) (lf 1098959680724205588) (lf 14429642899)) (node (lf 16711622839) (lf 819740897712701468) (lf 945870278205522000) (lf 16711622839)) (node (lf 67626206978131) (lf 900822184887795764) (lf 67626206978131) (lf 67626206978131)) (node (lf 8121147495) (lf 122606687289382) (lf 8121147495) (lf 8121147495))) (node (node (lf 6509830173) (lf 837761900606865448) (lf 9002947946860493013028) (lf 6509830173)) (node (lf 56630687899719) (lf 7379481348182792060968) (lf 56630687899719) (lf 56630687899719)) (node (lf 1827031) (lf 8855392020763685584954) (lf 1827031) (lf 1827031)) (node (lf 114852565098911132447113276) (lf 111057050468426) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 90068884532266470469812234) (lf 837761893560287248) (lf 7674674294856513683506) (lf 90068884532266470469812234)) (node (lf 12249124504285802504204) (lf 9150593959243499175976) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 66528037642313) (lf 9150539936938691559502) (lf 66528037642313) (lf 66528037642313)) (node (lf 3178773) (lf 6125057699778824273932) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 7674611223571009454092) (lf 1335431)) (node (lf 59926403964941) (lf 1008900880973791248) (lf 8560199075189475590194) (lf 59926403964941)) (node (lf 1712209) (lf 900814488306352172) (lf 1712209) (lf 1712209)) (node (lf 9150666052579047833768) (lf 9298167936022699835476) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11745222791) (lf 3277139) (lf 7453286327881157722132) (lf 11745222791)) (node (lf 33538661834773) (lf 981902372551442448) (lf 9002920938456868274236) (lf 33538661834773)) (node (lf 64327672045589) (lf 954858784151732270) (lf 64327672045589) (lf 64327672045589)) (node (lf 7852679219) (lf 936830092729516052) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627467) (lf 3449251) (lf 6789167521225479897124) (lf 12550627467)) (node (lf 846779546229620890) (lf 8043681221830785957916) (lf 134148204101720) (lf 846779546229620890)) (node (lf 51133398294605) (lf 981897974504865844) (lf 51133398294605) (lf 51133398294605)) (node (lf 66528306077753) (lf 1044932977064927282) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125355869642914) (lf 1080959579020197934) (lf 7674674288259443916838) (lf 125355869642914)) (node (lf 57730333745223) (lf 7379517376979811090472) (lf 57730333745223) (lf 57730333745223)) (node (lf 942187) (lf 8265105225299742343240) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 1098992666073096272) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1630343) (lf 3309875) (lf 8117414146134136815628) (lf 1630343)) (node (lf 103365704237220) (lf 1135002771930857488) (lf 9003001997752602951730) (lf 103365704237220)) (node (lf 62127843418129) (lf 7379535393577343860780) (lf 62127843418129) (lf 62127843418129)) (node (lf 68727060930661) (lf 9150666044325327929434) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14161207443) (lf 3539291) (lf 828743702544842772) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 6862945485923151052828) (lf 9003002003250161090620) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 8855337970971087274030) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 1004396186398179364) (lf 2007157) (lf 2007157))) (node (node (lf 86322065875085) (lf 3506559) (lf 801730900873592868) (lf 86322065875085)) (node (lf 16980091067) (lf 9298113862040845713436) (lf 16980091067) (lf 16980091067)) (node (lf 105181121531399715726983244) (lf 1117024657037197364) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1153058410315284664) (lf 936852082962071612) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8486322021408760414342) (lf 1080973869248479299) (lf 1044926380263669798) (lf 8486322021408760414342)) (node (lf 58829174317131) (lf 8265042157312772997160) (lf 58829174317131) (lf 58829174317131)) (node (lf 7047258149) (lf 1008919572671742028) (lf 7047258149) (lf 7047258149)) (node (lf 8657969249) (lf 7248535640) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10403029131) (lf 3522875) (lf 1044912086343942156) (lf 10403029131)) (node (lf 130853629149326) (lf 1080963973643681808) (lf 7748542339243313807416) (lf 130853629149326)) (node (lf 131956429430984) (lf 963864884029259820) (lf 131956429430984) (lf 131956429430984)) (node (lf 7449731119) (lf 1004403881369075724) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537312403) (lf 3228003) (lf 8560199058696801173524) (lf 10537312403)) (node (lf 1107986675685277846) (lf 8264916049926136627228) (lf 9002947967751213940810) (lf 1107986675685277846)) (node (lf 66526426882121) (lf 9150666020136072118318) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104664576213) (lf 1044925280483532836) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 221199) (lf 138549404860432) (lf 8560136017098110894116) (lf 221199)) (node (lf 581699) (lf 774711499985092648) (lf 581699) (lf 581699)) (node (lf 1008927827197329564) (lf 8265105215404137693238) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846119099) (lf 990900776048754758) (lf 16846119099) (lf 16846119099))) (node (node (lf 128105521160359) (lf 756690501989793808) (lf 936842186887659562) (lf 128105521160359)) (node (lf 1053962173398212746) (lf 8265096200508301541416) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16040927463) (lf 1080983764853276748) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 6051198665889813790732) (lf 3293443) (lf 3293443)))) (node (node (node (lf 81000834017446539126980612) (lf 3391821) (lf 7748371182666264117268) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 119852807847952) (lf 990893079266000952) (lf 1466419)) (node (lf 120410953375891) (lf 8265105209906579554348) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129722695761) (lf 76973062479884) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12416376981) (lf 3408241) (lf 1044916484659019796) (lf 12416376981)) (node (lf 16711622825) (lf 954848888547082268) (lf 114356457766992) (lf 16711622825)) (node (lf 104576584825608357357961242) (lf 1080966172666970164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7986667575) (lf 122606687453222) (lf 7986667575) (lf 7986667575))) (node (node (lf 352291) (lf 1134999476013858856) (lf 1044925280483475492) (lf 352291)) (node (lf 98531217821735768226848834) (lf 8264925063722461151272) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 70925010313305) (lf 927851479636213832) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304224719037) (lf 1044946171204460618) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 102816082649227) (lf 954855485616750608) (lf 7674692309255023198258) (lf 102816082649227)) (node (lf 43435743043599) (lf 9298275998224501112872) (lf 43435743043599) (lf 43435743043599)) (node (lf 108807751488355205487820872) (lf 9150548944137946316878) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293461) (lf 6936714439023520940044) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 8117306059743079727116) (lf 90117)) (node (lf 8633913991695749628042) (lf 1134999473395925008) (lf 7674737345251296985138) (lf 8633913991695749628042)) (node (lf 114912858300559) (lf 783720898263105580) (lf 114912858300559) (lf 114912858300559)) (node (lf 108807751488355205353373736) (lf 9150666037728258162766) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11543879818) (lf 3457359) (lf 6936723450620822208532) (lf 11543879818)) (node (lf 133603213631667) (lf 954876376337989648) (lf 990893080339775544) (lf 133603213631667)) (node (lf 1089990970954113170) (lf 8855419034664868462636) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 132507192074449) (lf 1004392886789505044) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3959660571) (lf 3539315) (lf 6936723459416915230756) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 1134992876326256668) (lf 1044949470007853136) (lf 94902964506261946789871642)) (node (lf 120410684874907) (lf 963880277192015924) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880279) (lf 122606955724842) (lf 16577880279) (lf 16577880279))) (node (node (lf 1466531) (lf 1008900880973979692) (lf 9003001990056021557284) (lf 1466531)) (node (lf 118211393167559) (lf 837761893560385576) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194929471084095471648) (lf 1117002666804346952) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609606779068) (lf 1099000918181838922) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 8560090967907697573900) (lf 1409392645)) (node (lf 7315365933) (lf 819750793317302288) (lf 8560226096787239862322) (lf 7315365933)) (node (lf 53331750412361) (lf 1116987273641361452) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315742795) (lf 8855419057754612645974) (lf 7315742795) (lf 7315742795))) (node (node (lf 5435957261) (lf 3490133) (lf 8560090972305744085012) (lf 5435957261)) (node (lf 33538930286629) (lf 1008926169741606928) (lf 936852083834486844) (lf 33538930286629)) (node (lf 121510330785941) (lf 819750794793762862) (lf 121510330785941) (lf 121510330785941)) (node (lf 111830139851395719213236274) (lf 122605479329812) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 18143888187405) (lf 3375485) (lf 8560054952304818077732) (lf 18143888187405)) (node (lf 1548349) (lf 927827290380402716) (lf 1548349) (lf 1548349)) (node (lf 68725718605853) (lf 1080980466318344244) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950943320) (lf 1099000916571226162) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88859811120685952419553314) (lf 131948911951907) (lf 8560136018197622521894) (lf 88859811120685952419553314)) (node (lf 14027399367) (lf 9297978760649094119464) (lf 14027399367) (lf 14027399367)) (node (lf 1990885) (lf 8855419050058031251528) (lf 1990885) (lf 1990885)) (node (lf 2056415) (lf 1004423677276291154) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1384583) (lf 3359031) (lf 8560181039900245147660) (lf 1384583)) (node (lf 1433647) (lf 113254932578320) (lf 846777890921480248) (lf 1433647)) (node (lf 101553901350691461298487368) (lf 900814488574951468) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 110016824881924623630630988) (lf 9298276037806919712880) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1220629) (lf 3342685) (lf 7748479269057321205780) (lf 1220629)) (node (lf 31339772796951) (lf 8855193845887406506012) (lf 936857580050448454) (lf 31339772796951)) (node (lf 135804116164807) (lf 1135002771931103278) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867061) (lf 1004411579561197604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 121508719730837) (lf 3489947664) (lf 7674674287159932289060) (lf 121508719730837)) (node (lf 139100905906333) (lf 8265123215508996046876) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709890978005) (lf 9150422830154240180278) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615723) (lf 1044938474623066172) (lf 8389615723) (lf 8389615723))) (node (node (lf 57727112241189) (lf 1008919577168183374) (lf 8117369126630537445418) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 954855485617045544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908965) (lf 981901273039798348) (lf 1908965) (lf 1908965)) (node (lf 17249018097) (lf 1044957723861254236) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11476885643) (lf 3227975) (lf 9003001976861882023948) (lf 11476885643)) (node (lf 7583686701) (lf 1080966172666970128) (lf 9002920936257845018680) (lf 7583686701)) (node (lf 102158438020456222141603906) (lf 1135001672419475500) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943823) (lf 1004413776973873164) (lf 16040943823) (lf 16040943823))) (node (node (lf 3691175955) (lf 3211625) (lf 8560226080294565445652) (lf 3691175955)) (node (lf 66524279136309) (lf 7379481341585722294300) (lf 8560280153176907939914) (lf 66524279136309)) (node (lf 103972048137830297584173128) (lf 100060658843700) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1135043461982863588) (lf 1004396186532397094) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269903) (lf 774711497837576227) (lf 9002902910864219226148) (lf 1269903)) (node (lf 1736904) (lf 8264916056523206393896) (lf 1736904) (lf 1736904)) (node (lf 1826911) (lf 8855337977568157040698) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 122608834936902) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15637881001) (lf 85767007469584) (lf 990885382684606506) (lf 15637881001)) (node (lf 51132458688525) (lf 9150548923247225389096) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911015) (lf 1135030259721961548) (lf 16040911015) (lf 16040911015)) (node (lf 3260685) (lf 7305577262904345001996) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 90119) (lf 3408159) (lf 6567788564747913576460) (lf 90119)) (node (lf 3020251149) (lf 837764092583575568) (lf 8560181060790966075442) (lf 3020251149)) (node (lf 113813078204559) (lf 8043564137036567134252) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905372803241) (lf 8855401042256591503444) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1140973575) (lf 3244369) (lf 9002758786880050085908) (lf 1140973575)) (node (lf 1089973376418857106) (lf 1117005965339246608) (lf 1098979471933669432) (lf 1089973376418857106)) (node (lf 48933972369429) (lf 9298167914032467279916) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753663541456) (lf 801722103908155412) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 6107389979) (lf 3277173) (lf 7748380198661611896868) (lf 6107389979)) (node (lf 103916399648939) (lf 7379535384781250838556) (lf 1044950569250914386) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 1135017065582231604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577650871) (lf 1004411580500721714) (lf 16577650871) (lf 16577650871))) (node (node (lf 88255274414894044227608610) (lf 95668450787374) (lf 7305712385186817523750) (lf 88255274414894044227608610)) (node (lf 963883583378350214) (lf 963862685005807656) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1153045214564942032) (lf 9150512912042392404040) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1056887) (lf 122609505861712) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4764852231) (lf 3326251) (lf 7748461250260765179916) (lf 4764852231)) (node (lf 59926403915789) (lf 927837185984806928) (lf 8117513246216660074546) (lf 59926403915789)) (node (lf 53331750412305) (lf 819749695282135084) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040943819) (lf 9150593984532266614870) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570207763) (lf 3178841) (lf 7305739396888977145876) (lf 5570207763)) (node (lf 64325255864357) (lf 1117024657037197328) (lf 9002956967253887303740) (lf 64325255864357)) (node (lf 16443482325) (lf 837765193303277614) (lf 16443482325) (lf 16443482325)) (node (lf 16443662515) (lf 1044957719029415956) (lf 16443662515) (lf 16443662515))) (node (node (lf 51131384569877) (lf 3506557) (lf 7305712384087305895972) (lf 51131384569877)) (node (lf 33539064438813) (lf 1008892084881031196) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057741) (lf 1117010363385823284) (lf 68725987057741) (lf 68725987057741)) (node (lf 113643749955258445145505848) (lf 1004417078461595704) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 96218610196615) (lf 1080963977066709046) (lf 936839987864404006) (lf 96218610196615)) (node (lf 15638012103) (lf 8264979106917989695528) (lf 15638012103) (lf 15638012103)) (node (lf 1892515) (lf 9298167929425630068808) (lf 1892515) (lf 1892515)) (node (lf 1153058960071049438) (lf 122609640243282) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 1138699) (lf 3522871) (lf 7748569336651822268428) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 123151745187856) (lf 9002857885863061717048) (lf 91277957943849737030778894)) (node (lf 132506252353743) (lf 8043681230626878980140) (lf 132506252353743) (lf 132506252353743)) (node (lf 110016824868412175078228012) (lf 666609717040283660) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46732801187861) (lf 3440993) (lf 846758101054357524) (lf 46732801187861)) (node (lf 101717107957927) (lf 774704901304713244) (lf 1044943972181147718) (lf 101717107957927)) (node (lf 1108007568553853078) (lf 9298113871936450363438) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676557187077582389332) (lf 1004417077119418404) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 990895282651873428) (lf 102265520603152) (lf 8560118002699601379364) (lf 990895282651873428)) (node (lf 516143) (lf 9150666010240467468316) (lf 516143) (lf 516143)) (node (lf 121510733455517) (lf 9298059833138968330294) (lf 121510733455517) (lf 121510733455517)) (node (lf 8255135803) (lf 1004413780866187334) (lf 8255135803) (lf 8255135803))) (node (node (lf 3825541157) (lf 1080980466318344259) (lf 828755795830571050) (lf 3825541157)) (node (lf 129207314800843) (lf 1116985074618302504) (lf 129207314800843) (lf 129207314800843)) (node (lf 1876133) (lf 1135023662652096588) (lf 1876133) (lf 1876133)) (node (lf 2105585) (lf 1099000919389798492) (lf 2105585) (lf 2105585)))) (node (node (node (lf 42333143932939) (lf 3424585) (lf 6125057704176870785044) (lf 42333143932939)) (node (lf 3020234769) (lf 981894675969933328) (lf 8560226100085774745656) (lf 3020234769)) (node (lf 102158438020456222074355730) (lf 9150512896649229615148) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040714415) (lf 1004418175020449804) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237127) (lf 3342697) (lf 9002956945263654748180) (lf 1237127)) (node (lf 1405189058262892584) (lf 8855220867485170778140) (lf 945870276863344720) (lf 1405189058262892584)) (node (lf 12691900407449987498056) (lf 1080963973643681844) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1135043461982748884) (lf 1004413778718703654) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1826959) (lf 92362466721827) (lf 8117504231320823922724) (lf 1826959)) (node (lf 1630279) (lf 783718697629237288) (lf 1630279) (lf 1630279)) (node (lf 778319) (lf 1008908577555447866) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419772) (lf 1004417079669555274) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 32438613270539) (lf 783718697226534928) (lf 1044928579286925354) (lf 32438613270539)) (node (lf 59928820162573) (lf 9150566937645734903848) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 7896161339924160348238) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 8559955859918876213260) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 747674511205515276) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 954857684640038928) (lf 7748542335944778924082) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 9297942734051098345516) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9150666052579048063144) (lf 9298140914424935563348) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5301985295) (lf 3162451) (lf 6789203541226405904404) (lf 5301985295)) (node (lf 31339638579221) (lf 1080980466318344208) (lf 891816087560699964) (lf 31339638579221)) (node (lf 64327672078421) (lf 837765192095268910) (lf 64327672078421) (lf 64327672078421)) (node (lf 7986913395) (lf 1004411578487455764) (lf 7986913395) (lf 7986913395))) (node (node (lf 14698127515) (lf 3375481) (lf 747687705345048612) (lf 14698127515)) (node (lf 138001394393259) (lf 900805692481929244) (lf 1098999263142838360) (lf 138001394393259)) (node (lf 53332555817037) (lf 131948912148532) (lf 53332555817037) (lf 53332555817037)) (node (lf 66528440295481) (lf 122607492595762) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 125905692598437) (lf 963865988708352046) (lf 9002812839971183280166) (lf 125905692598437)) (node (lf 1646665) (lf 1116985074618105896) (lf 1646665) (lf 1646665)) (node (lf 942181) (lf 9150539933640156676168) (lf 942181) (lf 942181)) (node (lf 974959) (lf 1044957723055947856) (lf 974959) (lf 974959)))) (node (node (node (lf 1171591) (lf 3244337) (lf 828739304498331660) (lf 1171591)) (node (lf 103915460059277) (lf 1008901980485435408) (lf 1044932977064869938) (lf 103915460059277)) (node (lf 44535388905489) (lf 8855256905078282829868) (lf 44535388905489) (lf 44535388905489)) (node (lf 15772246187) (lf 8855446081551400173658) (lf 15772246187) (lf 15772246187))) (node (node (lf 12013707411) (lf 3359067) (lf 828743701202665492) (lf 12013707411)) (node (lf 64325524299797) (lf 6420223628153316507676) (lf 1098981670956761148) (lf 64325524299797)) (node (lf 1098999269653364884) (lf 9150422825756193669166) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16846315699) (lf 1099000914557960212) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127663781805736280076) (lf 3408255) (lf 801730899531415588) (lf 85837127663781805736280076)) (node (lf 68723570810909) (lf 8043735265026314502172) (lf 68723570810909) (lf 68723570810909)) (node (lf 51132995575837) (lf 1080987063388209204) (lf 51132995575837) (lf 51132995575837)) (node (lf 136905641238713) (lf 1099000916973879352) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6715398561535624495238) (lf 927851485340483656) (lf 1044926379995103270) (lf 6715398561535624495238)) (node (lf 15638077641) (lf 900812289551695912) (lf 15638077641) (lf 15638077641)) (node (lf 1876069) (lf 954876376337989708) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 122610311200856) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 5033287691) (lf 3391803) (lf 936825695555420172) (lf 5033287691)) (node (lf 131403384938639) (lf 900819985864507408) (lf 891813888537444408) (lf 131403384938639)) (node (lf 131955422773448) (lf 9298059827641410191404) (lf 131955422773448) (lf 131955422773448)) (node (lf 7584211047) (lf 1004393985764278284) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182981059645083369476) (lf 3539297) (lf 891794097328144404) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 7822194192156302082076) (lf 8117504252211544850506) (lf 100617327796375)) (node (lf 66526426882133) (lf 8855446057362144362542) (lf 66526426882133) (lf 66526426882133)) (node (lf 112434676557187076642734132) (lf 122606553071652) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 270359) (lf 123156241842192) (lf 7674692301558441803812) (lf 270359)) (node (lf 17181409464) (lf 6715389554328785485864) (lf 17181409464) (lf 17181409464)) (node (lf 139103322218653) (lf 1135007169977614390) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315707) (lf 1004418178912763974) (lf 16846315707) (lf 16846315707))) (node (node (lf 101716168335525) (lf 1117024659922944112) (lf 7674692304856976687146) (lf 101716168335525)) (node (lf 119860593516682) (lf 8855364989270316662824) (lf 119860593516682) (lf 119860593516682)) (node (lf 7047274567) (lf 1117010363385823308) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 1099005867393450088) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42334217707533) (lf 3244363) (lf 6936714443421567451156) (lf 42334217707533)) (node (lf 1369155862459154472) (lf 1135017065582231568) (lf 8560235107285029503032) (lf 1369155862459154472)) (node (lf 133605361361107) (lf 9150539918246993887276) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584211053) (lf 1004423672578670604) (lf 7584211053) (lf 7584211053))) (node (node (lf 14429642887) (lf 3260781) (lf 8560280123490093989908) (lf 14429642887)) (node (lf 12416639145) (lf 837755296490618908) (lf 9002956978249003581520) (lf 12416639145)) (node (lf 67626206978123) (lf 102259682132020) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121147479) (lf 1004423674323501094) (lf 8121147479) (lf 8121147479))) (node (node (lf 6509830161) (lf 1008898686447255592) (lf 8560235096289913225252) (lf 6509830161)) (node (lf 56630687948871) (lf 783718699239850024) (lf 56630687948871) (lf 56630687948871)) (node (lf 1827023) (lf 8265105217603160948794) (lf 1827023) (lf 1827023)) (node (lf 114852675792886373586534460) (lf 122609103208522) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 102816082665643) (lf 900812289282998288) (lf 828760193877082162) (lf 102816082665643)) (node (lf 1695823) (lf 9298167911833444024360) (lf 1695823) (lf 1695823)) (node (lf 66528037642281) (lf 8043744299713359953998) (lf 66528037642281) (lf 66528037642281)) (node (lf 3195157) (lf 6272631652368769122316) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 8560054939110678544396) (lf 1204363)) (node (lf 4094009381) (lf 1080958476085461008) (lf 9002920932959310135346) (lf 4094009381)) (node (lf 44535523156041) (lf 94563100688428) (lf 44535523156041) (lf 44535523156041)) (node (lf 9150666052578913616040) (lf 9150666041026793046100) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13892706439) (lf 3293523) (lf 7674647256766074994708) (lf 13892706439)) (node (lf 64325524299827) (lf 1008923970718318608) (lf 7748569363040101335100) (lf 64325524299827)) (node (lf 102762974726248130400632852) (lf 1008901980485484590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986896979) (lf 1004417076045676564) (lf 7986896979) (lf 7986896979))) (node (node (lf 14698111115) (lf 3473785) (lf 6936741473815424745508) (lf 14698111115)) (node (lf 1126003273486450858) (lf 8265042150715703230492) (lf 9003056064037875679324) (lf 1126003273486450858)) (node (lf 68725718605909) (lf 1080977167783411764) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528305946681) (lf 1044957721042681906) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1368103) (lf 1116988376039227438) (lf 828753596807315494) (lf 1368103)) (node (lf 57730333810761) (lf 819747496258879528) (lf 57730333810761) (lf 57730333810761)) (node (lf 942147) (lf 8855401035659521736776) (lf 942147) (lf 942147)) (node (lf 2105583) (lf 1099000918584492112) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208351879) (lf 3375413) (lf 8560136003903971360780) (lf 11208351879)) (node (lf 95119165653132) (lf 100059182432272) (lf 1044932977333436466) (lf 95119165653132)) (node (lf 62128917192777) (lf 837764093791649836) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727060930637) (lf 9298239996915272777818) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013756563) (lf 3178845) (lf 9002839851673342902292) (lf 12013756563)) (node (lf 93091568025196665124454420) (lf 7379454319987958022172) (lf 1044938474891575356) (lf 93091568025196665124454420)) (node (lf 48934106488855) (lf 9298059828740921819182) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727597867123) (lf 1004400584444756004) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 103914386186381) (lf 3539327) (lf 9002812838871671652388) (lf 103914386186381)) (node (lf 139100906021037) (lf 8043744272225569259548) (lf 139100906021037) (lf 139100906021037)) (node (lf 105180088500219139439820828) (lf 1135039055815114804) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 1121531563521933496) (lf 1004418178241675324) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8486322024707295297670) (lf 113260637044812) (lf 9003056034351061729318) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 8855337967672552390696) (lf 58829979623499) (lf 58829979623499)) (node (lf 7852630117) (lf 1080977167783411788) (lf 7852630117) (lf 7852630117)) (node (lf 17249050873) (lf 14966161496) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11476770955) (lf 3350935) (lf 76973062422540) (lf 11476770955)) (node (lf 130853629116558) (lf 1116992771199516688) (lf 909828285704781880) (lf 130853629116558)) (node (lf 1728595) (lf 981879282807177260) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 1004406080392364044) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408787) (lf 3260771) (lf 9002920916466635718676) (lf 14295408787)) (node (lf 1107986675685179542) (lf 8855211860285916020764) (lf 8560235117180634153034) (lf 1107986675685179542)) (node (lf 53332287332425) (lf 9298239972726016966702) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028053) (lf 90167202013220) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 778267) (lf 756694358065217564) (lf 846766897147379748) (lf 778267)) (node (lf 614467) (lf 7600833269868454576168) (lf 614467) (lf 614467)) (node (lf 9298167940976811344028) (lf 9150593966940080570422) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9298289549712696230074) (lf 1004423676470984774) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15637749927) (lf 774704900767711248) (lf 8560226092389193351210) (lf 15637749927)) (node (lf 51132727140427) (lf 8855392010868080934952) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577798375) (lf 1117012562409111628) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 6124985642184786214924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 81000834017453136196747268) (lf 3490125) (lf 738671708655091732) (lf 81000834017453136196747268)) (node (lf 32439284441139) (lf 123151745384464) (lf 1044936275599753272) (lf 32439284441139)) (node (lf 1089990970954121427) (lf 8855401020266358947884) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 7584194665) (lf 122604942622732) (lf 7584194665) (lf 7584194665))) (node (node (lf 1515671) (lf 3457393) (lf 9003056024455457079316) (lf 1515671)) (node (lf 2039993) (lf 981870486713958428) (lf 1098992666073038928) (lf 2039993)) (node (lf 104576584825608357357895706) (lf 1116994970222805044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130803) (lf 1099000915765919782) (lf 16712130803) (lf 16712130803))) (node (node (lf 417827) (lf 783720896249823267) (lf 90167201955876) (lf 417827)) (node (lf 98530627489893313900199942) (lf 8855220874082240544808) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332555800609) (lf 963880277192048712) (lf 53332555800609) (lf 53332555800609)) (node (lf 139104664395965) (lf 1044957722653294666) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6862972516324592599178) (lf 963862685005709328) (lf 8117414167024857743410) (lf 6862972516324592599178)) (node (lf 100949364644900102929465358) (lf 783720896652492844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807751488355205487820840) (lf 9298122896727891165262) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326229) (lf 7305649320498383061004) (lf 3326229) (lf 3326229)))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 8560027917512914272268) (lf 155653)) (node (lf 1417261) (lf 783720896249823248) (lf 7748524321546269409330) (lf 1417261)) (node (lf 131405666967751) (lf 7600842279266732589100) (lf 131405666967751) (lf 131405666967751)) (node (lf 136905372803303) (lf 9298239990318203011150) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 94568470126730) (lf 3490127) (lf 7674593213570546450452) (lf 94568470126730)) (node (lf 837769598262853778) (lf 963883575726948368) (lf 9003002001051137835064) (lf 837769598262853778)) (node (lf 1744981) (lf 9150566939844758159404) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804368) (lf 1004393986301149204) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 6107144219) (lf 3178869) (lf 7305658340891777351716) (lf 6107144219)) (node (lf 94905178124558541550665770) (lf 7379517370382741323804) (lf 9003056057440805912656) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 1008916274136809524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880247) (lf 1004423674591936554) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351717) (lf 1080958476085461027) (lf 1044925280752042020) (lf 1351717)) (node (lf 113812943986823) (lf 900812289283096616) (lf 113812943986823) (lf 113812943986823)) (node (lf 106390194929471083827036192) (lf 1135017065582264392) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1139548161054572732) (lf 945870277333106768) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 801717706734059532) (lf 2483134469)) (node (lf 7315234829) (lf 837765192095219728) (lf 936846586276347954) (lf 7315234829)) (node (lf 62127843434569) (lf 1135001672419278892) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315742763) (lf 9150566962934502342742) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389081661512728588) (lf 3359063) (lf 801722104780570644) (lf 10035389081661512728588)) (node (lf 33538930286613) (lf 1080983764853276688) (lf 9002947960054632546364) (lf 33538930286613)) (node (lf 16443416787) (lf 7822239238048180518958) (lf 16443416787) (lf 16443416787)) (node (lf 16577896691) (lf 990873288258060308) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537319477269) (lf 3391869) (lf 765702103854563364) (lf 33537319477269)) (node (lf 33539064504365) (lf 954848888547278876) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555767885) (lf 1135023662652096564) (lf 53332555767885) (lf 53332555767885)) (node (lf 113643749955258445950943288) (lf 1004406083345154104) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88859811084653856798556166) (lf 131952334995508) (lf 9002857875967457067046) (lf 88859811084653856798556166)) (node (lf 15638012103) (lf 7379535391378320605224) (lf 15638012103) (lf 15638012103)) (node (lf 1876131) (lf 9150566955237920948296) (lf 1876131) (lf 1876131)) (node (lf 2023663) (lf 1044950569250971730) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1646727) (lf 3424567) (lf 9002902897670079692812) (lf 1646727)) (node (lf 3154468903) (lf 116553870114832) (lf 8117414170323392626744) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 7600959372857044434988) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 110016824881924623630630956) (lf 122606687084582) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 29139004465171) (lf 3318163) (lf 846758099712180244) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 9150341751067296202780) (lf 8560226107782356140102) (lf 93696104730989123407855654)) (node (lf 1108007568553951430) (lf 8265096203806836424750) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528306044981) (lf 909817291058266148) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 121508719730829) (lf 10939170832) (lf 7748461263454904713252) (lf 121508719730829)) (node (lf 1135011022429847708) (lf 9298140883638609985564) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 139103322218715) (lf 7822320307239519846454) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 1098981670956818492) (lf 8389615707) (lf 8389615707))) (node (node (lf 3825541159) (lf 1080977171206242382) (lf 801734199408476202) (lf 3825541159)) (node (lf 99740291179273090748661770) (lf 981877083783921704) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241445) (lf 1008922871206674508) (lf 15638241445) (lf 15638241445)) (node (lf 17249018081) (lf 120953527591004) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13624369291) (lf 3260743) (lf 1044912086612508684) (lf 13624369291)) (node (lf 3154452497) (lf 1116994970222805008) (lf 7748569360841078079544) (lf 3154452497)) (node (lf 102157552558725185994768402) (lf 7896134299634698403884) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943791) (lf 936825694683004940) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691175943) (lf 3228009) (lf 936830093601931284) (lf 3691175943)) (node (lf 66524279136297) (lf 783712102170083356) (lf 1044946171472969802) (lf 66524279136297)) (node (lf 12691792317210438565960) (lf 954863182198259764) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1135043461982863572) (lf 1004400584578973734) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1826971) (lf 774711505823563816) (lf 8560199067492894195748) (lf 1826971)) (node (lf 1867976) (lf 8855211866882985787432) (lf 1867976) (lf 1867976)) (node (lf 794719) (lf 9150485882748046737466) (lf 794719) (lf 794719)) (node (lf 68727329235005) (lf 1098987168514957382) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1044936279962468516) (lf 1080949679992307728) (lf 1098971775352111146) (lf 1044936279962468516)) (node (lf 59928551710733) (lf 9298122875837170237480) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781959) (lf 1117024657037197388) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 7674512144379207122956) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3473695) (lf 6789149493632830849036) (lf 155655)) (node (lf 7315234859) (lf 900814488306286608) (lf 891810590002561074) (lf 7315234859)) (node (lf 131405532717199) (lf 8264925065921484406828) (lf 131405532717199) (lf 131405532717199)) (node (lf 132506789159081) (lf 9150548947436481200212) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 3154255887) (lf 3260753) (lf 6936741465019331723284) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 1135020364117164048) (lf 7674737350748855124028) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 9150666019036560490540) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731804368) (lf 1004400583371014164) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10537361555) (lf 3309941) (lf 747687704002871332) (lf 10537361555)) (node (lf 103916399648923) (lf 837755297698627612) (lf 9003056058540317540434) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 116553870311476) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9150697582724241866934) (lf 1004413779524010034) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88255274378863047984037892) (lf 819750800632234030) (lf 7453286337776762372134) (lf 88255274378863047984037892)) (node (lf 1035941177416278150) (lf 981877083783725096) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140752589668560) (lf 9298086864632337252424) (lf 140752589668560) (lf 140752589668560)) (node (lf 1007735) (lf 990906273606893648) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4764917767) (lf 3359023) (lf 828739303156154380) (lf 4764917767)) (node (lf 59927477723149) (lf 954858784151683088) (lf 8560235103986494619698) (lf 59927477723149)) (node (lf 62127843434513) (lf 7600878308063751618604) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943787) (lf 9298167937122211463254) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570453523) (lf 3211609) (lf 7453313349478921994260) (lf 5570453523)) (node (lf 64325255864341) (lf 1135039055815114768) (lf 990895278289256508) (lf 64325255864341)) (node (lf 14832803989) (lf 7822257252446690033710) (lf 14832803989) (lf 14832803989)) (node (lf 16577880275) (lf 81371108990996) (lf 16577880275) (lf 16577880275))) (node (node (lf 51131384569869) (lf 3539325) (lf 7453286336677250744356) (lf 51131384569869)) (node (lf 68723570860061) (lf 1080949679992700956) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555702301) (lf 1008926169741606964) (lf 53332555702301) (lf 53332555702301)) (node (lf 113643749955257345633878072) (lf 122607895248952) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 127005338443943) (lf 1116992774085738550) (lf 8560226090190170095654) (lf 127005338443943)) (node (lf 15638077641) (lf 8855274917277769089064) (lf 15638077641) (lf 15638077641)) (node (lf 1990891) (lf 9150666034429723279432) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 1098993765584724050) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1006739467) (lf 3277113) (lf 936825694213242892) (lf 1006739467)) (node (lf 96218744414351) (lf 131948911951888) (lf 7674737348549831868472) (lf 96218744414351)) (node (lf 132506252353737) (lf 8265042159511796252716) (lf 132506252353737) (lf 132506252353737)) (node (lf 110016824881924623227781164) (lf 1004384090159480844) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10182836931262867980292) (lf 3473761) (lf 9002857866071852417044) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 6715389547731715719196) (lf 1044943972449714246) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 8855401021365870575662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434676557187077582258228) (lf 945846088077295652) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 990895282651873420) (lf 109962102112272) (lf 828752498637864996) (lf 990895282651873420)) (node (lf 17248526521) (lf 9298239962830412316700) (lf 17248526521) (lf 17248526521)) (node (lf 139103053766813) (lf 927841584031563830) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 936857580520210502) (lf 16980599003) (lf 16980599003))) (node (node (lf 7046766629) (lf 1008923975214694486) (lf 828755797172748330) (lf 7046766629)) (node (lf 120410416439435) (lf 1134999473396219944) (lf 120410416439435) (lf 120410416439435)) (node (lf 1892455) (lf 981902372551442508) (lf 1892455) (lf 1892455)) (node (lf 2105569) (lf 127550597431391) (lf 2105569) (lf 2105569)))) (node (node (node (lf 15944059559941) (lf 3490121) (lf 6272631656766815633428) (lf 15944059559941)) (node (lf 7583670313) (lf 1008916274136809488) (lf 936849884811231288) (lf 7583670313)) (node (lf 120410953392339) (lf 7896161321232462676012) (lf 120410953392339) (lf 120410953392339)) (node (lf 8855513644349823500462) (lf 76972190007308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1499287) (lf 3178861) (lf 990873288056700948) (lf 1499287)) (node (lf 12416639145) (lf 9150368772665060474908) (lf 8117513262709334491216) (lf 12416639145)) (node (lf 1794139) (lf 1116992771199516724) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 1004417077253636134) (lf 2023543) (lf 2023543))) (node (node (lf 122056126677134) (lf 92369915904040) (lf 8560226089090658467876) (lf 122056126677134)) (node (lf 47834058006599) (lf 6715398561528040243240) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843423) (lf 1080966172667117626) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658288700) (lf 945866978798223434) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 58827831877675) (lf 92362466721808) (lf 1098971775352274986) (lf 58827831877675)) (node (lf 59929625468941) (lf 9298140890235679752232) (lf 59929625468941) (lf 59929625468941)) (node (lf 66528037642343) (lf 8265096221399022469198) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457297) (lf 666609717912698892) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 6567806579146423091212) (lf 1138823)) (node (lf 33538124898317) (lf 963864884028997648) (lf 909824987169898546) (lf 33538124898317)) (node (lf 8781650092566125265038) (lf 819749693805723692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8855486620552901755048) (lf 8855446078252865290324) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745222795) (lf 3195219) (lf 6936777493816350752788) (lf 11745222795)) (node (lf 64325255864371) (lf 1117009263874179088) (lf 9002902924058358759484) (lf 64325255864371)) (node (lf 51133264076821) (lf 900815587817979950) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255348851) (lf 909808494965243924) (lf 8255348851) (lf 8255348851))) (node (node (lf 12550627475) (lf 3408249) (lf 9002758795676143108132) (lf 12550627475)) (node (lf 138001394393243) (lf 7822320292945868685340) (lf 127550597431384) (lf 138001394393243)) (node (lf 68725987057755) (lf 136347495530548) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926621122649) (lf 990889780932476978) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 1026915284316102818) (lf 981880387217866798) (lf 6936804525309719674918) (lf 1026915284316102818)) (node (lf 48933703852103) (lf 1134999473396023336) (lf 48933703852103) (lf 48933703852103)) (node (lf 876647) (lf 9298113886230101524552) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 114356457824336) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1237127) (lf 3326257) (lf 9002839847275296391180) (lf 1237127)) (node (lf 103915460010125) (lf 1080959575597105168) (lf 1098976173398622258) (lf 103915460010125)) (node (lf 62128917192781) (lf 9150404810258172526636) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930667) (lf 9150593986731289870426) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161191059) (lf 3391835) (lf 8117396136133673811988) (lf 14161191059)) (node (lf 64324987297813) (lf 756690502795198492) (lf 8560280145480326545468) (lf 64324987297813)) (node (lf 1761367) (lf 9297996778346138517550) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 1004393987374891044) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663780156267462668) (lf 3441023) (lf 8117369123332002562084) (lf 85837127663780156267462668)) (node (lf 12685107373) (lf 8265096193911231774748) (lf 12685107373) (lf 12685107373)) (node (lf 68725718556701) (lf 1117015860944044084) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284712) (lf 1004411581171810364) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8486322024707362447522) (lf 1008916278633300040) (lf 1098969576328855590) (lf 8486322024707362447522)) (node (lf 1663051) (lf 7600959370658021179432) (lf 1663051) (lf 1663051)) (node (lf 7315726437) (lf 963883575726948428) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 127550328922200) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 5033517067) (lf 3440955) (lf 9002947933666353479692) (lf 5033517067)) (node (lf 96218677297294) (lf 100060658843664) (lf 9002902921859335503928) (lf 96218677297294)) (node (lf 131956429430990) (lf 927836086473424940) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584211023) (lf 1004396184787566604) (lf 7584211023) (lf 7584211023))) (node (node (lf 83418980840616371454885892) (lf 3162467) (lf 9002902902068126203924) (lf 83418980840616371454885892)) (node (lf 828762948696850582) (lf 7895981168451274506268) (lf 8560226109981379395658) (lf 828762948696850582)) (node (lf 53332287348809) (lf 9150593962542034059310) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028083) (lf 990882084351082532) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 516129) (lf 131952334995472) (lf 846766895805202468) (lf 516129)) (node (lf 2097340) (lf 6862963506918730334248) (lf 2097340) (lf 2097340)) (node (lf 139103053717661) (lf 8855392018564662329398) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250203) (lf 108858027212870) (lf 16846250203) (lf 16846250203))) (node (node (lf 11342766245) (lf 1135039058432458864) (lf 846770195682263082) (lf 11342766245)) (node (lf 128656686538890) (lf 9150512894450206359592) (lf 128656686538890) (lf 128656686538890)) (node (lf 7047274535) (lf 1135024762163740748) (lf 7047274535) (lf 7047274535)) (node (lf 3252619) (lf 134148204101727) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42334217805837) (lf 3260747) (lf 7305649324896429572116) (lf 42334217805837)) (node (lf 11216124825265393434640) (lf 113254932774928) (lf 945857084065988664) (lf 11216124825265393434640)) (node (lf 120410819158163) (lf 9298113870836938735660) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584211049) (lf 1044912086343737356) (lf 7584211049) (lf 7584211049))) (node (node (lf 14429905047) (lf 3342701) (lf 990873289130475540) (lf 14429905047)) (node (lf 16711622839) (lf 900805692213329948) (lf 990906273405534288) (lf 16711622839)) (node (lf 51133398212635) (lf 954865381221548084) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147447) (lf 1044926379995160614) (lf 8121147447) (lf 8121147447))) (node (node (lf 303139) (lf 1080956280485314600) (lf 9002956954059747770404) (lf 303139)) (node (lf 47834057990151) (lf 7600842277067709333544) (lf 47834057990151) (lf 47834057990151)) (node (lf 1843297) (lf 9150593969139103825978) (lf 1843297) (lf 1843297)) (node (lf 139105067245757) (lf 990902975072010314) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 96218878664843) (lf 92364077334544) (lf 828760195219259442) (lf 96218878664843)) (node (lf 44535523139655) (lf 9150666016837537234984) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129453998121) (lf 8265105228598277226574) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227925) (lf 6567779557548658819084) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 765688909715030028) (lf 1335435)) (node (lf 3020201997) (lf 1116987273641295888) (lf 7748569357542543196210) (lf 3020201997)) (node (lf 53331750412365) (lf 954857684640104492) (lf 53331750412365) (lf 53331750412365)) (node (lf 1925227) (lf 9298239993616737894484) (lf 1925227) (lf 1925227))) (node (node (lf 13892968591) (lf 3342675) (lf 7748434233061047418900) (lf 13892968591)) (node (lf 29140480991253) (lf 1080981565829988368) (lf 936852082492309564) (lf 29140480991253)) (node (lf 12544308438262711230484) (lf 1080959575597154350) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 7986896947) (lf 945837291984273428) (lf 7986896947) (lf 7986896947))) (node (node (lf 14698373275) (lf 3506553) (lf 7674611236765148987428) (lf 14698373275)) (node (lf 1126003273486450842) (lf 8855337961075482624028) (lf 1098999263142969436) (lf 1126003273486450842)) (node (lf 51133398294557) (lf 1117005965339246644) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926621024345) (lf 122607492759602) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 30239724216359) (lf 1135002774548742190) (lf 8117396146029278461990) (lf 30239724216359)) (node (lf 1477229061658452038) (lf 7896026211044618059816) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 106994141370981130044981282) (lf 9150548940839411433544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105567) (lf 115455096979538) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 846753703007846412) (lf 13355835527)) (node (lf 103365704237196) (lf 102258474123280) (lf 9003056040948131495986) (lf 103365704237196)) (node (lf 53331750363153) (lf 8264979109117012951084) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727060930605) (lf 9298276025712291807322) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 14161240211) (lf 3244381) (lf 7305757411287486660628) (lf 14161240211)) (node (lf 93091568025198314593222676) (lf 756690504405811228) (lf 9003056046445689634876) (lf 93091568025198314593222676)) (node (lf 47834326425623) (lf 1008901980485681198) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306159669) (lf 1004403882979688484) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 121506572230797) (lf 95668450910254) (lf 6936804524210208047140) (lf 121506572230797)) (node (lf 12684992669) (lf 8265105201110486532124) (lf 12684992669) (lf 12684992669)) (node (lf 105181121531399715726983196) (lf 1135043453861691444) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1153058410315186360) (lf 103360469073980) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1384489) (lf 123156241842252) (lf 1098969576329019430) (lf 1384489)) (node (lf 50032947060747) (lf 9150485872852442087464) (lf 50032947060747) (lf 50032947060747)) (node (lf 7315693605) (lf 1117005965339246668) (lf 7315693605) (lf 7315693605)) (node (lf 17249050865) (lf 134148203995224) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13624254603) (lf 3547567) (lf 1098955282677694476) (lf 13624254603)) (node (lf 1071952929991475342) (lf 900822184887795728) (lf 8117477220718175928376) (lf 1071952929991475342)) (node (lf 50033618231379) (lf 1008900880974053420) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 891789698409218060) (lf 16175194343) (lf 16175194343))) (node (node (lf 14295474325) (lf 3309923) (lf 7748569341049868779540) (lf 14295474325)) (node (lf 1107986125593821334) (lf 9150359765465805717532) (lf 990902974870650954) (lf 1107986125593821334)) (node (lf 66526963769429) (lf 9298276001523035996206) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641205973) (lf 122606553235492) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 778263) (lf 783715955829489692) (lf 9002857874867945439268) (lf 778263)) (node (lf 680003) (lf 7822194198753371848744) (lf 680003) (lf 680003)) (node (lf 1135030266232520860) (lf 9150666024534118629430) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 1044943972181205062) (lf 2072701) (lf 2072701))) (node (node (lf 12416524453) (lf 783712100156669968) (lf 936842188229836842) (lf 12416524453)) (node (lf 59928820162635) (lf 9150539916047970631720) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257863) (lf 1135026961187029068) (lf 15638257863) (lf 15638257863)) (node (lf 3457287) (lf 6567707499954620760076) (lf 3457287) (lf 3457287)))) (node (node (node (lf 95118293049483) (lf 3359055) (lf 8560027921910960783380) (lf 95118293049483)) (node (lf 92487031301390908245950482) (lf 131948912148496) (lf 101162318233656) (lf 92487031301390908245950482)) (node (lf 981902380739747986) (lf 9150548925446248644652) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 7584194641) (lf 1098955282677751820) (lf 7584194641) (lf 7584194641))) (node (node (lf 1515669) (lf 3482023) (lf 1098959680724369428) (lf 1515669)) (node (lf 16711622825) (lf 1008892084880834588) (lf 8560280156475442823248) (lf 16711622825)) (node (lf 121510733439179) (lf 1135009369000722484) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712130791) (lf 1004411579963850794) (lf 16712130791) (lf 16712130791))) (node (node (lf 1351843) (lf 783720904101576748) (lf 1098968476817227812) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 9150368779262130241576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106390194929471084095537232) (lf 981894675969966152) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1153060609606975708) (lf 111057922941002) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8633913991695816810658) (lf 1008898681950502928) (lf 8560136024794692288562) (lf 8633913991695816810658)) (node (lf 100949364644900102929432590) (lf 6715398563727063498796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 108807456308923179341512744) (lf 8265123242996786741326) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375389) (lf 7674584201973245181964) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 738667311950757900) (lf 286725)) (node (lf 3020251173) (lf 94561490010128) (lf 891810588660383794) (lf 3020251173)) (node (lf 114912858267791) (lf 7822203208151649861676) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789388489) (lf 9298276019115222040654) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11544002701) (lf 3178833) (lf 8560036929110215540756) (lf 11544002701)) (node (lf 1089973376620322978) (lf 1008919572671741968) (lf 1044936275868319800) (lf 1089973376620322978)) (node (lf 51133264076883) (lf 8855446056262632734764) (lf 51133264076883) (lf 51133264076883)) (node (lf 140753663541480) (lf 765693306889125908) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3959644179) (lf 3195253) (lf 7453232293481722200100) (lf 3959644179)) (node (lf 94905178124558541550665754) (lf 819740899189112860) (lf 1098992666073202768) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 1080973869248479284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781975) (lf 122606955888682) (lf 16577781975) (lf 16577781975))) (node (node (lf 29140078370853) (lf 1080958479508570156) (lf 9003056033251550101540) (lf 29140078370853)) (node (lf 127008023109831) (lf 92364077432872) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709958095056) (lf 7896134315027861192776) (lf 123709958095056) (lf 123709958095056)) (node (lf 1153060609204125884) (lf 1004418179583852624) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 9002812825677532119052) (lf 2483200005)) (node (lf 33538124849165) (lf 900815587817930768) (lf 9002947954557074407474) (lf 33538124849165)) (node (lf 44535523123217) (lf 6863008545114027376684) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255266891) (lf 9298140915524447191126) (lf 8255266891) (lf 8255266891))) (node (node (lf 1204243) (lf 3424599) (lf 9002812830075578630164) (lf 1204243)) (node (lf 64325524332597) (lf 1080987063388209168) (lf 945859281747066940) (lf 64325524332597)) (node (lf 14295916693) (lf 8855256906177794457646) (lf 14295916693) (lf 14295916693)) (node (lf 16846332147) (lf 1004423673115541524) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537050976269) (lf 3416479) (lf 6789203550022498926628) (lf 33537050976269)) (node (lf 33539064504349) (lf 963856087936237596) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057749) (lf 1008923970718318644) (lf 68725987057749) (lf 68725987057749)) (node (lf 113643749955258445950812216) (lf 1004411580903374904) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88859811120682653817520134) (lf 131948912074804) (lf 8560181054193896308774) (lf 88859811120682653817520134)) (node (lf 1646791) (lf 837761894768394280) (lf 1646791) (lf 1646791)) (node (lf 1925351) (lf 8855446071655795523656) (lf 1925351) (lf 1925351)) (node (lf 2023647) (lf 1044957723190165586) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1646761) (lf 3473719) (lf 909804096448970764) (lf 1646761)) (node (lf 7449468971) (lf 117653515960336) (lf 8560136028093227171896) (lf 7449468971)) (node (lf 123709085573321) (lf 7822320301741961707564) (lf 123709085573321) (lf 123709085573321)) (node (lf 110016382146554406048989228) (lf 122608834625599) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 46731190509587) (lf 3375457) (lf 8117414150532183326740) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 9297915703657241051164) (lf 936857581392625734) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 8855392014166615818286) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528305913909) (lf 1004413778584485924) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 846763051944411276) (lf 4496719888) (lf 828752497295687716) (lf 846763051944411276)) (node (lf 516155) (lf 9150593952646429409308) (lf 516155) (lf 516155)) (node (lf 123709890977949) (lf 8265042165009354391606) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615675) (lf 1099000917242314812) (lf 8389615675) (lf 8389615675))) (node (node (lf 7046766631) (lf 1008922875703066708) (lf 9002812842170206535722) (lf 7046766631)) (node (lf 99740291233316286277107722) (lf 1008898681950797864) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2007269) (lf 1080980466318344268) (lf 2007269) (lf 2007269)) (node (lf 2105593) (lf 122610311331932) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13624500363) (lf 3293511) (lf 9003056020057410568204) (lf 13624500363)) (node (lf 7583686697) (lf 109956263641104) (lf 936849883469054008) (lf 7583686697)) (node (lf 102158438002440724053245970) (lf 8265069181109560524844) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911055) (lf 1004417075508805644) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838921751) (lf 3260777) (lf 9002947938064399990804) (lf 5838921751)) (node (lf 66524279119913) (lf 7822203199355556839452) (lf 9003056054142271029322) (lf 66524279119913)) (node (lf 12691900407449987498068) (lf 963870381587218484) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 1117027414004498644) (lf 1004403883113906214) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237135) (lf 774711499381112872) (lf 7748569349845961801764) (lf 1237135)) (node (lf 15302557896) (lf 9150359772062875484200) (lf 15302557896) (lf 15302557896)) (node (lf 778331) (lf 9298059835337991585850) (lf 778331) (lf 778331)) (node (lf 68726792364093) (lf 1099000917913403462) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1400875) (lf 1116978477548142608) (lf 8560280135584721895466) (lf 1400875)) (node (lf 59929625501773) (lf 8265123222106065813544) (lf 59929625501773) (lf 59929625501773)) (node (lf 16577781927) (lf 1135039055815114828) (lf 16577781927) (lf 16577781927)) (node (lf 3326221) (lf 7748299120674179547148) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 7674593209172499939340) (lf 155659)) (node (lf 33538124898341) (lf 94563100622864) (lf 9002902918560800620594) (lf 33538124898341)) (node (lf 8781650092566125297862) (lf 8855220876281263800364) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136904835670185) (lf 8265123246295321624660) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5301739535) (lf 3293521) (lf 765693307761541140) (lf 5301739535)) (node (lf 33538930286643) (lf 963886874261880848) (lf 8117459208518689669180) (lf 33538930286643)) (node (lf 51132995624981) (lf 9298239971626505338924) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753663492304) (lf 1004406080929234964) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 10537361547) (lf 3342709) (lf 8117315080136474017828) (lf 10537361547)) (node (lf 138001394393267) (lf 8855274910680699322396) (lf 1044956066809086040) (lf 138001394393267)) (node (lf 1810525) (lf 119852807847988) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 936846585403932722) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414891845003001860) (lf 837765199141748782) (lf 8560090982201348735014) (lf 88255274414891845003001860)) (node (lf 1035945575462789254) (lf 1008898681950601256) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 843877) (lf 7896161336625625464904) (lf 843877) (lf 843877)) (node (lf 1007727) (lf 1004423677142073424) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 8117396131735627300876) (lf 4765048839)) (node (lf 103915460059301) (lf 963865983540641808) (lf 9002956961756329164850) (lf 103915460059301)) (node (lf 53331750395977) (lf 8043600165833586163756) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846250187) (lf 9150666042126304673878) (lf 16846250187) (lf 16846250187))) (node (node (lf 10134659219) (lf 3277145) (lf 7674674278363839266836) (lf 10134659219)) (node (lf 33538661720085) (lf 1135043453861691408) (lf 1044938474623008828) (lf 33538661720085)) (node (lf 134705007206549) (lf 8264979110216524578862) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880243) (lf 122605479493652) (lf 16577880243) (lf 16577880243))) (node (node (lf 85835946946058649289785356) (lf 3359103) (lf 7674647265562168016932) (lf 85835946946058649289785356)) (node (lf 33538661785629) (lf 1116978477548535836) (lf 33538661785629) (lf 33538661785629)) (node (lf 68725987057693) (lf 1080983764853276724) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905775554745) (lf 1044936275599810616) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 127005875314855) (lf 1080966176089964602) (lf 9002947947960004640806) (lf 127005875314855)) (node (lf 1712329) (lf 9150422822457658785832) (lf 1712329) (lf 1712329)) (node (lf 1990819) (lf 9298239987019668127816) (lf 1990819) (lf 1990819)) (node (lf 8658067577) (lf 1099000918718709842) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 2885787659) (lf 3326265) (lf 8117504218126684389388) (lf 2885787659)) (node (lf 131403384971431) (lf 136347495333904) (lf 7748524324844804292664) (lf 131403384971431)) (node (lf 1080987069898670280) (lf 8855337969871575646252) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1957999) (lf 738667311078342668) (lf 1957999) (lf 1957999))) (node (node (lf 10182981046450943836164) (lf 3490145) (lf 7674737328758622568468) (lf 10182981046450943836164)) (node (lf 135802102669491) (lf 6862963500321660567580) (lf 1098987168515063878) (lf 135802102669491)) (node (lf 53332287348821) (lf 8855419035764380090414) (lf 53332287348821) (lf 53332287348821)) (node (lf 112434528969722038816768052) (lf 1004418176631062564) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 990895282651824268) (lf 10939367440) (lf 9002839860469435924516) (lf 990895282651824268)) (node (lf 1540280) (lf 6420241649148895789096) (lf 1540280) (lf 1540280)) (node (lf 139103322218709) (lf 1008906378532192310) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 1004417079401119814) (lf 16980598971) (lf 16980598971))) (node (node (lf 57728185999397) (lf 1008926174237950042) (lf 9002839863767970807850) (lf 57728185999397)) (node (lf 129207314768011) (lf 7896134297435675148328) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449944167) (lf 1008923970718318668) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 127558314983528) (lf 3162371) (lf 3162371)))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 6567779561946705330196) (lf 24740957921293)) (node (lf 7583670289) (lf 1080973869248479248) (lf 9002947957855609290808) (lf 7583670289)) (node (lf 133605092925651) (lf 8265096202707324796972) (lf 133605092925651) (lf 133605092925651)) (node (lf 1974385) (lf 122604942458892) (lf 1974385) (lf 1974385))) (node (node (lf 1761431) (lf 3195245) (lf 1044916484390453268) (lf 1761431)) (node (lf 1515703) (lf 9297942725255005323292) (lf 8560235120479169036368) (lf 1515703)) (node (lf 51133398278219) (lf 1135007169977434164) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147507) (lf 1004418176765280294) (lf 8121147507) (lf 8121147507))) (node (node (lf 2214830097) (lf 92363473453096) (lf 936838889694953508) (lf 2214830097)) (node (lf 56630151028807) (lf 6862972514117985091624) (lf 56630151028807) (lf 56630151028807)) (node (lf 1827035) (lf 1116994970222952506) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672121417788) (lf 1004418179181199434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 90068884478223274941366282) (lf 819747494782369808) (lf 6936804531906789441586) (lf 90068884478223274941366282)) (node (lf 12249124504285802504266) (lf 8855446054063609479208) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 66528037642341) (lf 8855392031758801862734) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 9002677717688710758412) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 6936741460621285212172) (lf 1204359)) (node (lf 59927477723179) (lf 981879282806915088) (lf 8117477217419641045042) (lf 59927477723179)) (node (lf 8781650092016033906830) (lf 837764092583641132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9150634525732254580904) (lf 9150593983432754987092) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13892706443) (lf 3227987) (lf 7305712375291212873748) (lf 13892706443)) (node (lf 33538661834789) (lf 1135023662652096528) (lf 8560199080687033729084) (lf 33538661834789)) (node (lf 64327403610133) (lf 95662612316206) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679251) (lf 1004413777510744084) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698111123) (lf 3424633) (lf 6567806592340562624548) (lf 14698111123)) (node (lf 102816351084699) (lf 7896107269240841109532) (lf 1099005860212703320) (lf 102816351084699)) (node (lf 53332555816989) (lf 138546787221556) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528306077785) (lf 1004423675128807474) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 125355601207458) (lf 1008901984982138926) (lf 7305739406784581795878) (lf 125355601207458)) (node (lf 57729796874311) (lf 6863008542915004121128) (lf 57729796874311) (lf 57729796874311)) (node (lf 942183) (lf 8043744296414825070664) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 122609506025552) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1368199) (lf 3162419) (lf 7674692288364302270476) (lf 1368199)) (node (lf 846771849111306380) (lf 1116988373152940048) (lf 8560280139982768406578) (lf 846771849111306380)) (node (lf 53331750395921) (lf 9297978762848117375020) (lf 53331750395921) (lf 53331750395921)) (node (lf 68726792478797) (lf 9298167939321234718810) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013723795) (lf 3490139) (lf 8560117993903508357140) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 6715371533333206204444) (lf 990895279363031100) (lf 93091568025198314593337380)) (node (lf 48934106587207) (lf 8265042160611307880494) (lf 48934106587207) (lf 48934106587207)) (node (lf 9224480056519836713138) (lf 765702102982148132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736230924) (lf 3473791) (lf 8560090981101837107236) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 8855392004271011168284) (lf 12685107357) (lf 12685107357)) (node (lf 68725718491165) (lf 1135030259721961524) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445854497302812360888) (lf 1004413780195098684) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8486285992611741450374) (lf 1080973869248479267) (lf 8560280133385698639910) (lf 8486285992611741450374)) (node (lf 50033081294923) (lf 7896107275837910876200) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852597349) (lf 981897974504865868) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 127558314950744) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9597722763) (lf 3506491) (lf 8560235083095773691916) (lf 9597722763)) (node (lf 130853629149350) (lf 954863182198259728) (lf 7674755362948341383224) (lf 130853629149350)) (node (lf 1080987069898670280) (lf 954857684640301100) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7449927727) (lf 1004400582834143244) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981059645553156100) (lf 3195235) (lf 7674755343157132083220) (lf 10182981059645553156100)) (node (lf 1107986675685277862) (lf 8043555121041219354652) (lf 936859780415881290) (lf 1107986675685277862)) (node (lf 66526963769431) (lf 9298167915131978907694) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641320661) (lf 1004423674189283364) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 221207) (lf 136350381572112) (lf 8117414159328276348964) (lf 221207)) (node (lf 2097336) (lf 7379472340983537303592) (lf 2097336) (lf 2097336)) (node (lf 1135030266232520916) (lf 9150539923744552026166) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 122608834773062) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416524455) (lf 1135043456478969976) (lf 8560199070791429079082) (lf 12416524455)) (node (lf 128657491845258) (lf 7896161319033439420456) (lf 128657491845258) (lf 128657491845258)) (node (lf 6912794663) (lf 1008926169741606988) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 134155384815724) (lf 3285391) (lf 3285391)))) (node (node (node (lf 80999653353768227677749252) (lf 3342667) (lf 7674584206371291693076) (lf 80999653353768227677749252)) (node (lf 1369155862324903952) (lf 117653516156944) (lf 9002956965054864048184) (lf 1369155862324903952)) (node (lf 133605361377491) (lf 8043744281021662281772) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926084186217) (lf 1044912086343999500) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1237141) (lf 3285391) (lf 9003001981259928535060) (lf 1237141)) (node (lf 1515689) (lf 85767007666204) (lf 1044949469739286608) (lf 1515689)) (node (lf 50033349713947) (lf 1008908577555300404) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986798647) (lf 1044957720237375526) (lf 7986798647) (lf 7986798647))) (node (node (lf 319523) (lf 1116985077504344104) (lf 990882084149723172) (lf 319523)) (node (lf 56630687883271) (lf 7822203205952626606120) (lf 56630687883271) (lf 56630687883271)) (node (lf 53332555800657) (lf 9150666026733141884986) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304224719069) (lf 1004423676739420234) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 102815948431499) (lf 927833887449874448) (lf 9002839868166017318962) (lf 102815948431499)) (node (lf 61028197556295) (lf 9298239969427482083368) (lf 61028197556295) (lf 61028197556295)) (node (lf 66527500509225) (lf 8855401038958056620110) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277077) (lf 6789140486433576091660) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 7674647252368028483596) (lf 1335443)) (node (lf 7315234853) (lf 1135001672419213328) (lf 936846584934170674) (lf 7315234853)) (node (lf 62127843434573) (lf 1008900880973856812) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449976939) (lf 9298276022413756923988) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837190347636870) (lf 3391829) (lf 801722103438393364) (lf 927837190347636870)) (node (lf 64324987412517) (lf 1117010363385823248) (lf 8117504244514963456060) (lf 64324987412517)) (node (lf 14832804051) (lf 1116988373152989230) (lf 14832804051) (lf 14832804051)) (node (lf 8255332435) (lf 1004418175557320724) (lf 8255332435) (lf 8255332435))) (node (node (lf 8043618171440365453450) (lf 3187075) (lf 765702102512386084) (lf 8043618171440365453450)) (node (lf 1126003273486385306) (lf 9150485866255372320796) (lf 1099005860212736104) (lf 1126003273486385306)) (node (lf 68725718605901) (lf 963886874261880884) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926621024313) (lf 1098976173398417458) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 30239321546759) (lf 100060054863924) (lf 8560118003799113007142) (lf 30239321546759)) (node (lf 12101532535098593321030) (lf 8264961092519480180776) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1892581) (lf 9298122893429356281928) (lf 1892581) (lf 1892581)) (node (lf 2056439) (lf 122609640079442) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 9002857861673805905932) (lf 11208417415)) (node (lf 846771849111306380) (lf 109955995041808) (lf 1098976173398786098) (lf 846771849111306380)) (node (lf 62127843385361) (lf 8855274919476792344620) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722466349) (lf 9150666047623862812768) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161436819) (lf 3277149) (lf 7453331363877431509012) (lf 14161436819)) (node (lf 1499191) (lf 8043537106642709839900) (lf 1098981670956924988) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1080959575597350958) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867109) (lf 1004406082002976804) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 103914386137229) (lf 92369915805712) (lf 7305739405685070168100) (lf 103914386137229)) (node (lf 16980091053) (lf 8855401011470265925660) (lf 16980091053) (lf 16980091053)) (node (lf 105181121531399715726917660) (lf 7379535399074901999670) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1153058410180968632) (lf 122608163684412) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 2751782949) (lf 131952334995532) (lf 6789203553321033809962) (lf 2751782949)) (node (lf 58829979639883) (lf 9298059825442386935848) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852564517) (lf 1135020364117164108) (lf 7852564517) (lf 7852564517)) (node (lf 17249050849) (lf 134155384815704) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11476787339) (lf 3162439) (lf 8560280119092047478796) (lf 11476787339)) (node (lf 3154485289) (lf 102259682131984) (lf 8560199078488010473528) (lf 3154485289)) (node (lf 63228026216531) (lf 1080958476085723180) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194319) (lf 1004411577950584844) (lf 16175194319) (lf 16175194319))) (node (node (lf 116558702747794) (lf 3342691) (lf 936830092259754004) (lf 116558702747794)) (node (lf 1515577) (lf 9297933718055750565916) (lf 1044946171204403274) (lf 1515577)) (node (lf 66526426865737) (lf 837769590141796404) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104664461525) (lf 1098968476817285156) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 86441664369572614215221262) (lf 1008892084880957468) (lf 8560181053094384680996) (lf 86441664369572614215221262)) (node (lf 15369674953) (lf 7895981175048344272936) (lf 15369674953) (lf 15369674953)) (node (lf 1135028616763703452) (lf 7822320309438543102010) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732084845) (lf 1044957722384859206) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 128105521160357) (lf 85765396856848) (lf 9002947950159027896362) (lf 128105521160357)) (node (lf 44535388921869) (lf 8265105207707556298792) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257831) (lf 1080987063388209228) (lf 15638257831) (lf 15638257831)) (node (lf 3178765) (lf 6789068428839538032652) (lf 3178765) (lf 3178765)))) (node (node (node (lf 94568470126730) (lf 3408207) (lf 738671709997269012) (lf 94568470126730)) (node (lf 92487031319405306755432466) (lf 136347495530512) (lf 1098979471933505592) (lf 92487031319405306755432466)) (node (lf 1089988771796639890) (lf 9298122878036193493036) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7584161873) (lf 1099000914021089292) (lf 7584161873) (lf 7584161873))) (node (node (lf 12349259924) (lf 3506545) (lf 6567788577942053109796) (lf 12349259924)) (node (lf 1531963) (lf 1080949679992504348) (lf 990906274479308880) (lf 1531963)) (node (lf 121510733373595) (lf 927851479636181044) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130775) (lf 1004413778987139114) (lf 16712130775) (lf 16712130775))) (node (node (lf 1368227) (lf 783720897659125804) (lf 8560280132286187012132) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 9297942731852075089960) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106389051217826615441096736) (lf 1008916274136842312) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1153060609606975676) (lf 122609103372362) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 8633859947400709554314) (lf 1080956277062172688) (lf 846774593728774194) (lf 8633859947400709554314)) (node (lf 114912858300615) (lf 6862972516317008347180) (lf 114912858300615) (lf 114912858300615)) (node (lf 108807751456828358694338600) (lf 8855446074954330406990) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3391773) (lf 7748371178268217606156) (lf 3391773) (lf 3391773)))))))
set_option maxRecDepth 524288 in
private def p34188 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc8f953c78146499c1d78363276f121406953ab814e16942d0820103fe0bfc121827f04ea47cc05f9271183601c49ca536da4fa087c041927d0b8e49fc2d993ab0466121492183630ec619ec1c9936c903b000c2d285c724fe172c8a3935f0042029c93e81750b66168405991f30d324f1c9e488110fa220dc13f82ff279e472c101881d27a2466a40ec5a10b8e49fc00185cb228e4d7c2d28021016647cc05381750d3216cc93e93c7279220443e8883704fe0bfc9e791cb0406090c05a9271276e207424285d5034a00bc9e653d19e5a093405753cf8b96451c0ba85c724fe000c2d2935f004202cc8f98699014e16cc93e93c7279220443e880b524e24edc46a848506ba18942ce85d3279b49449e5c3a706c54f260ba93c3205a062c1028229000e490a9e3c5cb278b07348a353c382ea00941158190a76f0d7440888170fa21f5c449890b08d21b449da84ed0eba1d849219279095a050c2af53b18c46191a9afc5a5056a0a7c85991f3103f02cc01040038b96000a003c13f00fd000e9db927d0006490c2d285a11e5a451c012902d000e472c11993c30401001e9db9147006e466c0e1927d02ee00e492885d30052091440f935e800700a401b919b007249442e98017276e4ec48e593b9042e189400181770b8e49fc2d985a50b46070c158818b10221f4440e8825106e069c0f88007057e0bfc14691f2a76300dc8cd81770b8e49fc2d985cb228e070c158927d276208a40c553c3806a00cc9e0c31102d94ede9db8037031a466a9dfd35511d94ef648888f0a77705b49d6c13b00fd06360bb85c724fe16cc2d285a10b96451c93e81c3031a063c102821304520a7c9d691caa76f4edc9dcc5cb228d4ede014803924a220443e8881d006e466c0bb85d3038606949db824523954ede93e93b18b42169401c92510ba600dc8cd88110fa220740148177038606941218203034e0afc46a8359006a00cc2e385b31e5a4ec42ce862324b60f5c08e816ca76b0ac49d9c7630da14ec600b927f0b4a168c34c828923e54ebe33d85fca75b0804921830b23e54e3e0e693349133226424c849124f213f493848999132242c9c786d10ec249e29d5c2b5004e05d410282332726490c40b87630fae242c36842d38b8649ec0ba85b30b4a168c2cf8f2d27264cd40c890b3037a070c15880b323360a2c1449243006e0b4c0db830d004202540b653a98e1603d416c53a5a74a4cd29d3c66f08a54e960de8048a747168c00e801b0b8e172c93f9147004a064414f828b23e54e86109822b2396016c816486fa4fa172c8a3804b10de42cc9d0902d07ca08ac1b1927d0c460d6c2e3927f0b6612b4253927924e21d84277937926ba0f1a9d0c5cb228e21bc8598f2d273b01649ce486fa4fa171c93f85c324f616cc0ba8027056a21bc816805b23960d8c10984852726205440b87d50fae23c43fb93a107c249e424f92710156034a9d0c623273f19ec323486fa4fa188c025822b10de0d8a9cec057273703dc0b653998b460da29cbc6b30eb20a2a9cac491015603529c9c5bf056a06429c8c70b01ea13229c7c4ed09fa49c49c6c35d0d2e02ac234538b924a249c3f5538981aa4e1e40b938591ee1fda9c1c02502ea121409492790956127c93f9271056a02ac0c89381902e1f5c3fb80d290df16f4012817506b60f949c0927f056a064440888150fa21f5443788d50fc223c41e283c700f601e4325864707e6148c337842d24f2499c24f8453075a0e8c938927b24a21a5c2e9859ca7030d6c25284ab24e249e4277812907c60f1c03d886f123e1f7a9bfc65f0d154df6330825aa6f7210c49889128c9b016c03f46498ada1632168c3dd001107662ef81d905a200fc0dc45918c9a1644324468f81f205b2344c6890f361a3a9bcc62307c2192a9bbc63300ce0f529b6c645016316542fe40af816202bc0b6535f841a4db2209c66b08251e1e2b9866b082d1e163c287970f0d4cee0c1933a80130024001935e904715cc20947db8fb6208a9bac82110cf23144335373923e21ba42fc7d110bd0c060be8196800f001c002829b06014dc648f8824a6df2184438536d800e000c31281eea6d703bc0b6484f8fb6213a9b4c7d711314d9e004800126cb174c1be53638fa6238a9adc5c326b50c06180869904fd21863e98860a6c3172c9a9535f8c460f129aec86f123e23b240fc81f03494d6e1d68364a6b3171c2588368903f207c4908826a6af172c2e19004a6ab247c40e535382fa06629a8c8cd0fdb23f43f6534f81e203cc01040eb81d603a4010534d8e9a044c284534b808206e29a4c33706a94d1e428893112454d160598288a6871e6c375c1f504b11b9637585a30dc94d0610f821d040e407299fd17b044a400299ed189044a4022548ca951522135c547533b81661aac1445337a50a0ac48a4533582ea0632141c17f0b520a0c0dd5333a66a4ccc99b915d0522480299ad335054e0a3c151913aa6731e5c088831ca66f0a541559128a6674ccc99ad33505360ac48935335a29e0a5c8fb5333a27a47bc14f924aa65f19f433f92baa65b19f433f923aa64f4cb4993932f266335fc2208a66a65f10ec2128db8a65b4cb46ef8a7d087a3602996d3292657369c21b8a6ea65310bc219841b150d4c9e2188435083e3622992c79d264700ec01f816ca6431e743cb811d0a11) (ReplayFast.packedGroup 6 0xa8418347d182ea16ec3e85459895a0da2181c34706050c1e1a3830686130d1c18444f98ace13e225fc569097d13062b484c087fb15ac1fe43c386b60f0a1e3c35b078d0f061ad83c088d30d7423445818aca16022bec5650af915fe2b2857e889b15b4226540f82fe503a9f6c57127d94f5e0b993d6a7d718a49f553b98d6a4ee29e1c5bd27851f5e01c87d6a72f060c9cb48f1868e23c240ec3591039466e2b7919aa69b15349a644178ae6105a0fdc18103f507fe0c081fe83fb06040fe45058ade14129a2c183268910462b98410881f15cc20744158ae610520dcc17f037106d60bf81b4837705fc0dd420183020802142c18305090a260c18288836705fc0d944cd8ae21332265c571099513262b884c8a68702549a1428d83060a32143c183050d0a2e0c1828a8407060410144c58ae21312263c571098d16262b685888a1b15bc28645098ade1422283c56f0a0d142e2b7850a8b0f15b42c3458b8ada162a9ffc18127fd515e2e48300832f05f40cb53918ae24e42437c18310dd07660bf81d8a8ab0cf4695544f84d6308a422c35717262114695cc23135309ac527484585de0d54a278d091a7a0cd419e8cfb16021d1c081832317260114527816f108a3ad49be826504e2327c69c809d089a347469a842b22120ecca21484599da0d244d494471a5615a437c80e70592212442288d11232203c42a815f061202240f39453836606e42f18258a8a302d406f480b9016057aa27c9a9032d513633082568ff323143fc80d2a897170430994498b521b8aa23c0ef283922a646888a8a88b246442254438cc21a1aa20c111028d4df613882651a724df464f543fa7ca24321c8c0410bd20e42a1ec099012a0082a1dc0ed05b150e62a78588a70710d49c15437820604c2a1ac7b709ba14a4a11943382e2234c098880790ba201aa18c74f063516162b28584a85f13742698bdea85b177c30b542b8cba196c2d8542981da0b52a13c1710a5215943db93e10e46509646589179232245aa11c56502e214a42c054218bbe184aa0fc5cb0329506e35a941a80fb043c03e8146a83b15c49a5940f0e0e132aa0dc0bf08fd5066312804f0b3a07bc46f882b90b620aaa0bc1610295505605a8480a827502ca0754119dae3b3c2438ed2a81f00dc0dc540d8ade15c423d540b8bce178c3d5427d82f609f2a04c0b508fd501e3e08352a80b03b416d540382fe177c0da54018e9e0c7a9ffc63300ce08029fec7af0d861db20ccc17d0b9206629fdc25727f319a433285b0a7ef12dc274458d82f2013c0f8444d889a1f242c653f58f9a0d5a9f9c79f0f2e1cf29f8cdd91bce14546ef53ef8f621db29f6c0ef09914fae0bc805503e14fa60be82350331065e2e58196a7cf02ac01382b509224e049c953e5918a1fe23fdc85b0ff51d6e2d385a90eb54d2e2f4934aa7c7032c09853e189ba16029efc7c10f054f763e68354a7b70d049ecc7c106a94f5e2b287b90882160a9eac5bb0ec6192a9e9d37110214f4641b87f0a79f15cc2b88390a79b1f3432453c980aa07ba41bc91f106d4f1e9e3863d0c7e378a9e3cc5d0c76322a9dcc0bf09050b1e1a482c6a75717140ca51c182f205ec8e053a380ba0f4a9d0c571269e0084086816ca70711042148a74905b24c4416536d91924d7e49387fe832b05f40ca41b782fe06da9aec05d07a94d2e0bf934aa4e317043998612a4a3041427d44138ae6027420951cb80ba0f5a8cdc75108e61422467c8d1119d23c63a5810b060d22662b685510b1121be35a80bf05111f562ce87d50c9520962dc818e903b175c017837e8fa7198434540038006170c93d47d1856208a40c8473f81560ad4069473b8e7e1e6439d459b8f7a1df2169d3bd102906363b083ed0c95000e2e3927f00061f4c34c91f30b96451c93e93a10b36496c02e902d004a0b4c40887d1104a06322cdc00324fa172c8a393a10b8e49fc3e9869724e2166c2cc804b003616cc2d1886f06be0ebc240926709da0f7433c83c726ba191a3e9c7d324f91fde0e6820726691f4e3e993b88faf167c1d4838c8fa7000c2d9817527421f4c1ad862310de0ebc1d3926724a20f7433c85d30c8e16743eac8ed123e23523e9c5c700064e8493f85b324b601748168025031a20943e8881105a64f0c14f91f2831b000c92d805d205a009403391cb0c4a171c9d08175009649fc2d981f105fe4e8c40a88170faa1f5c47887f70cf6191c1f583ed24ce49e41d78363090a127c2569271216602ac15a938301a9000e2e3927f0b6616942d080030b96451c0ba935f24fa008440e90b3004e4db43e9919b0baa063440888170fa21f5c46a889906b6188c2ce47d38b8e49fc00185a50b96451c010936d039a1f4a44cc89924b54db634b869924e202fc8f948e38ec2126436847d38b96451c40e90b3004e171c93f800326be05d42d9818f10221f4446a8825102e1f5c2d2802124fa167c79687d32396189410988e324b60d6c02a859d03de174c121925103760e9c1c7836308e24e42471c5b30b42226644c83d68fa7172c8a3881d2166009c2e3927f00064d7c0ba85b3031e20543ea88f110261f4c471936d0b8e49fc00185cb228e4d7c93e902d04562074859802702ea16cc0c788170fae1fdc40987d3106220443e888370b4a008405385a10cf64eac12093c704ea090c10182ff0616)) (q (ReplayFast.packedGroup 6 0xbdc5c9548b8bfe52269b18812a9031e6c12d5419919e16129b5c7cb06a949460b78d350caf0cb432b4d358a5e1ecc2c14c2383e61e5c3cd831f02c65062184c74706111fae2e383668def15c49b5460d98461fac52786f70832494469a87c90c19494692886f6a85b1f2c34646f7a85a1bda69ec0d900411bde5278d3502e61bdc1918341067a0cdca408d3c9847308c52754878a8e1622611cd390dee09bc19e8c22a9071f3468e546781120564a33547188da4fb2a1cc7b928724f5a80cd36311dd345612a825b0cca0802306c60d1a291bde37b8a4f28e234e43de9018a8e351c41378c22a8ff1d2c1db84faa8f3024c1fe5471867e1bda580c7cb1a391bde5808d3d285a34d429787b302e20c8c5278d15086e01c42c188c9119a4d7c3f6813302b2029232bc74702060d1c29787b302e2159446388c910a24d7c4858309060e04c4099876f0eda24dc02786250d3202a4038864711da4dc441b880f03de09f437b865711b5516e37b827ca85b1f3480c541983e609629b2c63b0f6214dc0828745076e1dbca3884faa0331fac68ec2f706ad34263b7892d900e24b2306c4330842342468e860d26c933ee0f1868c908b08ac80c47eba85a34f4a418845066e33ec3a3833d18461fac69a8323149e05cca3f48458fd634d469e9483160205c43d9852f0b0650643e58845030a516c6118d150f6605c42978583119221e403a9478a90b00dc0db54838fd6494469a5481984633ec3a3947f9a2a51f63d9852b0c82513ea1c85828fd750b43f5541d8bbe06da3f5cd3d279a2e4ca0e94191a2a293c2258d1d011e1fac580833d289d1fae191853702de01c405287eb26be21e4099810319f651e419a8c22a8f319041f8541d9a2a5074a3c547b88324f32a3ccd090866293aa3bc1130a1551d632a83faa8e717a41c7547190da24aaa37c2d30c9551960b89464a8db03740a4546b823a1d64285546987061042a33c30903ce0962a0ccd3928322e4a2a9c5530b1151969eb936d0265518e07680fea8c30174042545f82664db42c14845908a50b65c98a4f04d60cfc611439f86da0e7a676d3b50091211667688448fd321f43f44d2b8cc2096264fc66b04b121165808d3d108a143c29785891a6921166958c9f108934ae580942d1a5634d2a2ec039009134ae69e8845172634ac0b887b328b6160c2178d14a8b723249af88c710a20c8c19a8cfb02061d1c184813328ab079c034823aa85b50b45805453846a507aa16cb93285a1922a23c5c306c150b61918419149e05bc138826b1a72308c22583351a2a347467d8071011e040c052813310071fb44014c9f8726293c5c9826504e209ac64f8d3918461984117868704ae1714a1644f98e8a13e2a1cc76f284f242c464541d9726113469c941984e2293aa09c50f0b1120ae415880ca7cf171418053e181b603fa928d251149d4f2646d88c6a76b00cc01a816c9013004c4044845908a0d5a9c9c15f11bd4df61c184ca918b1d1446253658cbe1a32422c84519db51545c949a98f6614bc2c04845972621141778ced033a327c580819b1a1234f44d48a4ea4a310dc68a49a982de0c8c4d4827126fa308c69c809d066a19842268d1d19f6095c69a842b02061d1c0f387b30a5e160c184893b90b2234a49cc0bf0d6a0a2a422c2df108924de3b685bb0edd24d60bc9418926705fca29493182fe511a497c17f2825249e26e9426924b05fca0e49218f6e4f82471c5bb11c5247e2df93b4831b16ec0c649198ada50e2488c17527cd23f631493c891a31f2c34548c58ace494245bc35926c921760139392904b05d441247f78b721fda0c4c175031107c60bc81f083df05e40f743c986b60f222c1c5650b050de61ac837886ff0d641bf42c986920b220d3c177034d068e0bb81a2834b05dc0d243c586b60f12162c34905890c161a3830484970d2c125418f82ea063a0c5c175031506460ba819084ff05ec13f446786ba119a1bdc35906f50df61ac837c87030d641c0446386ba118a235c35d08d511961ae846489f7159c27d43fb8ad60fea42cc85d10b1212e42e884a82bf23440af48a391a2228a402c8d1100921ee468887a910b2344442486d91a222da3f7c8d10fdd216e468886c906b216c41a481b90b6206a3f3c85b0fcd004e46280129183231446048b1918a22c2447c8c5111d1f9646287e49137231444d403191fa00c247dc8fd11f5220e47e8882905f23f441748d992322362450c919114120fe48c883e914f2464453486b923221aa485c927124922d649388b4913f249c44f4879924e21e2429c92710a520f6493883c91b724c446d47d992621f62459c9311165229649888a490fb24c443e485192622142421c931108523de47b890a917f23dc45f48af91ee22ba426c8f7109922f648888bc911724444454873922221ca419c91110651f8648887e0915b2484456488992422222418c9211061203e48f880e8f9f247c3e74893923e224a3cac9370f29240e49d8794920324cc3ca48df92721e5246ec9350f29236e49787948d47240c35148d992021a8a2cec8db0b39235e46c859c91ab235c2ce480f91aa1672406c8df0b39202646e859c82bf203c0af47dd901a057a3ecc80902bd00c63ee803080271f6400947cf8f9e004a3ffc1710aca160c46489270ffe040c09889250e8e1db4463893110a2) (ReplayFast.packedGroup 6 0x34d419994c6a9b705cc04794db0b09546608e87590a111ce63dd86db0e7153263d994c8aa2f1544a8ac7c50b1150060818747060d0cee19d9400a5a7144c1db841d25a5544e3e284530c91544619e8354aa1f1e6c992825aaa1b05cc21e8584aa171be407382c8aa070be4a814d098a6e3422a84c8531201541e40d880caa0b509c3b955038f8e0d5a684c32d1a1154060e881cb230953de46588cd122e23ec39587930d01234e42588d2a78f53dc9e38c869c33148c28e8e18a9ff089410f9004a9fb089410f8ff6a9f740cc10e914ca9f3461410e9064a9ef4f1c72086411bbd53d6a7a92870e364c7aa7ac7170e424a2aa79c6f329d6247446788a90b0a054c25f533fa67e087c10e905aa9e30d1c3a3865511b553be31e8772a9db03d426654eb8de61c9aa74c10d028d539e05e80b902d918fe31f863b19215396295852d0a262d12a71c46d0989537e1d78362a9bb0ecc30c54bf8aa2161aa5dd4bb1552107454554bb886e108470054b7822205b28e9c09b0cbe474aa58c111063d52a621a84291b795196a548e3fa8ca38faa54d4a9088210b470054a9955210a454554a78cd6027420a54a581ce52eaa3ec4411b5129a620e8437085e29a2a32cde5083a380aa1cd43915522aac21a8a7ea87350e421b84411bc950e671f84391bc14c8625886e68c371aac37346198c32167c30d51ff81ce1be40af8849058d466e04c81b104b5357606d80209a8711b42644cd19a86045c1424a6580ba020a52dca5b19a229926adc66b297d350e43794dd050d33466ad8337069e350c31d833727ba4d243d8860d04de52c429593d7287223243a2890b0ee61b24668949f18e635746424cd184d20cdc99c94a719923344176854b10de4c8271cc7cd0b1135d631882009ab738e431d860d04de5194287852b0a62147c6ad8c89162231ca6adc60d067a4f746ba94b71c2e38d46ad919b04f647faa32c26f0f6251949ee87cd27ea0cf462094cb0e8e0bb43b78c35124609ec42888f1290e3212a32c26f28ca3104644874728715196138833d069e519417b8bf0a8cb09c4a1c874705ee2eba8fdc0dd029538e6138826f179631846bbc33d18470bdc1a74a6594b618346f28a65066e4d241a793dd0f5a38fc0b984371846379429585831192242ca2787730e8a1b2471c8e1b1abb152c95b4c238c823234a4f94a894cb3794532852b0a6238fc70d8b118f9a2262532ca6527ba0cf464687cd04d634745fa4a659aee1d1c6f2860d1c7e1ecc0b984370b0651f446388c9191a2144485833d0eda1b2470d8a651aba09ec4788e390a96466c8fd4a65867a533252dc60d18462c444f38a7f14b62994a328aa927ba4fd419a8a1d04da0bdc500546593ce29fc52d8a650a6e18ec3d88171168e23249af890b0ee6519417b8a0104da099c50e949f146d519653f89e7069e0cd40438a1d00ea04dc156903294b714dc31d87b10e8e040c3b7892b1246233c428830704f6296c5a394e115512d1e0b884351a692c46611860d16222d1c9ee93f5066a0bdca6554138e8a1dba5a3d4df168e504c6a1863b00e205bc3d8826f29624f5ca1c9465119623243c68157288a4d7c48594a5026e1dcc61a82ad05420b1aa6fc26f15ba527c1348aeca99b0bbc1a75413a826532ca4f94a784e209a45be541385da528c1a783352999350e1378c61293e09a46604b119846183458887cd2826183458887cd1a3a09c43d88bcb158a538c5d74b1196222d1e6a18b470a6e37826a1c52f0a562cba588c7b129ca05cc22093d7294e537c46588c91a8635bc588944526be242c31d807128721dcc09b81330f1a0ab41508157058d53963d88b471aea3784a71c16f0c7601c468454df8f621d1c3ff944f0c762cbaa53c4410f6209c413494a729462f2c56294df175d529e57687ff1965308e3068aab16963794a718d77184638fc9ee93f5066a323413594a698472aac5a58de529c635dc29b807102de10dc3d98d3511924d7c48581371846021c646864104d61dcc5fa82ad05ee40caa71c53700e205bc081874702661ff4428830704f63574a6f8e3f29c30bbc9fa54df886e1ecc3ff54dd8d661422a67c527299d536e1fd888391062332a6cc2d50e0a0a2aa6bc27b11e1531607394c4a9ab02cc14254d381ea132aa68c5270e8e533e9f7942727ad5336134826f1821532e138826f16cd53262c094c7a84e1db2a62c569068e1be413d82c72987212c481544f8f66513aa60d43d04b552fe04e825aa97b11d406054bb8df20b1aa5cc04327c303ac9f08020a96f09c41348bf129463352a5ac1631045528e17683570f321e6ca5154b3925a04caa58c26904de3354a4f8c8890af201442b4d0982061d1c68481328fff14bc3ff47d9868e21443ec830701c252be13c82d8a95b058c28554aba6c62352611c335069e308ca54ccd904ca529e17b8bf4a94b09a41388335069e308c17b8b7ca94706a412d816705b5466e14382850176466aa50c46d2721527e19a8c22993f027464f549d802620a2a4dd3b500415266a138580a3a70e1420a4d398426474a5c9c5a12395293e3e486488c1b293c306936b1a720d3c1388b929847308c1aa45538f7e154a184c1030611525e086810f0041525607784ca86130cb4184487f916a21faa49c0dd01fd524638187aaa91f0edca46c65907f51abe35787aa9727))) (q (q (ReplayFast.packedGroup 6 0x56c49ac8b32acbb15b42b7851d2cb9597e25b95f3ac9e3d6a599d62100d205942b78ea71d2e052474f84ef2be62ccc2438ea2abe73a5c75396211d3e13bc1f187a32be615b42b7965d8a52375aad8c4b11d4e3a5c75795b1094a3a7aad8c62307c60dccad8937311da171cb2e820504564d4c741565d8c465532b2dc6ab2caf02cc145563d85964ceaaefc1dd06013f4e35595de9f9f15bc2b993a29f87245c46e4fb790be224c23384650b2e0edc1bc4fa7805e175c1be4f938d2e50fc9ca4f7ba84a1caa015c02b0f9d3d7e11a81989e3700e49e74eab8f461e742b6856f0aae15640a2877e86e70dcc7db8fa686e73f3cb2b8fd30b7658f47bd862306b63e4c2b8856f2772592c78d8eab02f61a6405482a12cb2121424f8fc307c2238cb278905121a3d7c9b9880f27ca0dcc00480d2acb34e64a0656579f6e3e9cb2ac4a52c413ede7db8f93096e3d7cb27c5710ae6593ab29c3db0aee0fd46dc56519a222bdc28b8d0eac9f00e41d3838aac9b0ebc1b2564b894e11f2b1ed63d2c923e9aad9c2192b6559262b8856f0ae60f4c1e8801b0b5a120ab23c56d0ade155ab22c4ad0ab1590e2b7857300ce18cc1ec56418ef6156ab1fc6ab051558f67c98fb7096e3d7c1d39636ac7715bc2b983d10b420da2b1cc5710ade4ee2b1bc5710ade15cc1c4838b0b4e00541ec563381a650fea1f86d09f273e4c3d4879d2c6e1a1cb1956378ada15cc3378454ac5b15c42b78dcd0a2a3752b15c5710ae658acb168df708562a727c9ca851f2558d63d4879d0d0d2a162b685710ae658d454d8a77083a2a12b1ac5710ae658d421584371b6958d62b685710ae637d42108dceac6715b42b885731c5237dc6e8841d08aa3e4ab18c74b2a12535ab17c27104de0bdc5af562d8ae215cc2148441150958ae2b685710ae637d4714842d153558a60ee9456ac4f15c42b786910d2e39acb12c0b50905588e14e8e5688fb15c42b7847cac431aa4a06447d816a11f2b0fc2b5031d587672f83911ca5586e01c838aac331ecc3b94b3996721454599431f8eb2047418f561785f60d5ab0ac17f02fa0792a39c04128e5584e2248414ac23159429386c11242583ea12872686c312941b0560d8f861cf2b05c2f305b54f4605486990542034c9e8827eac1316dcaab560785fe0802b02c02f034956c602883e32b61580e115885caad70144311956aac0317741c655ef844e57ba3f1d3850fc51f7601887dcabff4e249e1489b913620e2afec7a50d0957ce22d850f2be557ee1588227032157e61858200abef1c5c27155f58aea1582af9c50509de0f8c6e155f18b5206e2af7c2af024e4e240c855ed8d9657ae31d85f8abd318cc1eb55e78b6a56b4af2d4892669578e1f586790c8d5506aa08644a74f188c1f295d5274e191aaf0c3eb14f9561e31186792b0d577e185828aabbb4e4414455d580a2188caea458d8c4a08642c655db859606e2aebd5d706f1576645b95d7aaf61192aeac3e50789574e1658288a7034e049e155d184562442ae7c0ef098d53b638594ec87ff16842cf83ff071a00541ea55cd80360212ae5c4fd282920260f180fe83db006c04141eb8b7e1a640c7827d034320dc408419f83da07ac0bb819f03422022ae4c0a92701571e05686a108d1571647b88f2ab874d540d255c18c4a191aadfc015010556f600d8284a767124434b93b284e7091413955bb8e321b3aadcc5ad050d56de00d8080ab6b08ac99a55b38c4a0632ad8c4ef078d56be0c582d385a6191aad6c5d30cf256b2ad5c5d32b5556b61cb85fcab570e5c9b7c67f0bf90b461fa82d126de4d9aad4c5d30bf940662da85d3072e19e42fe90190c8d569e1348646aadf1d9cab755a58b5a080aad1c2ab031d4fae314882b27d501ae03587ceab434d8c2fd559f8e6e567638c860cab3716b437155998d5202d4254847eab2f52242fd559580ba564e0a28080ab2318dc407558f828a08e2ac6c04f00f1562e1f988b6ab1318cc0338202ab0f0f7432354aba95617faac2c625101d560e38b83991b05560631483c4aaff074c1805419a8322122abac5b7054255d2abec61d26b955ee9b48864aaf316e4a458824aaef16dc2ff88e711ee1b2c295851f1c69550e054829d2a854e9e1f993a6aaeb1a64aab4d8991362062534ca69265236242108a6caae717a402081baaae30e9c1b0556f8b7a06441699378aadb0054040556b9022206440a93730fca4ef41e28079085a191aab4c5c328b1559e02888190fca01eaab2c3ff26ed558e2e98378aac313f48e5555f80720e3aaaec0550c520f1aaadc05100f5556633d8644aaaf1c5c24b86ceaaa7171caa955558d521b82a23c3b1288d554e2558368aaa302fc35a828c8abf13f42af554f81a650fc367554d8b6a4e7aaa5c6ab050d55260a0954780ba02023f0c7e11029551638b860caa87034c9c38824aa8316542fd553d804e54f2a9fc6a1015a119aa9ed381031d54ee0c895398d9e54de47b8816aa6b0ec41b25533806e06caa98c44b149d54be1a3874711b554b60c0817f04ad182e3e1860b0d0d1abe35986aeaa571bd413d82e305891dbe3a3876eaa5342bc93782b522851bae010943d0dd506260138188aa4f01c40b78132aa4b171c1b2552381de16243cc84caa91b024ca465521a6d21672a8fd3ed2a3b1e643d28686aa3714543a287b302e2) (ReplayFast.packedGroup 6 0xdcc1608e5f094639ac3ce85710f4e1cd47378717096e1224706428fac520a3a160c28f1cf60dcc16096291cfd0b062b985710722394c25685b5094639ac1ae96270faa0b0448284bb0d961c5c73744bb8ada15bc3ae87630ab6050c72d42c18baa05dc2da8ce4851f0dcc0b4879d0f4e396425d82db1ca60a3c39b8e7f0e3212b41604ce5901e0cec3118ccf9caa590c73142c1851e39fc2518e6b0faa355c1608e570166037c3068143054e396a3eac4891cdd0a3e2518e6b0ae215bc25794ab2676396c72b828f058233a4673845d19c912ee72c8e7b06e61ea43ce87a703a21a1c33d81d528ae1cdc73f871917e90cee0bc85b52b09068e25c83730f461e740b284bb0faa1d743be87830b92515c0cc822f27d206f4102833b1caa39ecb2d86250b6a19ec72b864511da4d540ee8e590346075472941a38baa091416081a28fab12e43ea89c1199e38943ce83549c4b1e7468e9452999f0dcc3d4816b0f3a15b42b78e731cf61d843b38e7f1cb617240cc822f2afe096472a86871ca6091433d8ccf0a2a334a3eac4bb09720dcc3d4879d0d0e389471d87d51c8239ca71dc79d0ade38ec33d8e7b1c8308d41aa47d58faa19ec73d8fcf2c96190a3eac56d0ade1f52712c8d713831e741ab47d58faa390246bc1dd283d1f5628993f08c873dfc2778faa897712e41b987a30f3a15c42b785731c9a38447578ea70b6a12ec759877d0ec24e8c74b835b0c460f844e08ddd09de3a7c9dc8e8d0d32235c9de864289773a9c75784b91c9a0dcc3d487a30f3a15b42b7857327463a5c1f08199046a1e0c343867b27e112e625d8ea300ee12ec741939f09720dcc3d1879d0f4e1f5475987350e2e3894753877d07da3c1e3b08de89c4b590c744862502f216d4b1d849f0af63a7c1ae8e251e0b06f40cb47d589721f54255963a8fab12ec3ea8d8bacaa3a7a3ead39f09763a9c1f6806902ca052403b8e830b920dcc3d4879d0ada1f543428e9b0cf215dc6ef47d58ada15c42b7836507463a4c25b8dcd1b9e145c59344bba73e01dc25c964306e612ec75c8f071dae592c7678ed328221f54aac8ee08fab16d438b86972b6657142bc44bba73e12ec25c46358c6a17e22bcc7610d9512ee03483730f3a1e9c2e595592c7612b439a87d51f960fb42bc95df097515e67e5856d02ca15e4a368d8a8fab1e9caac879d2c761cd43d184ad0efa590c1b987d51e0a3c0c1f687610e2e37a23ead5592c7612b42e5964b06e6591c38b87d51f3d591e3d395590f3a1cd43d184ad0efa172c1b987a90d0e59342b6857328ca3e3c3b0867b1c851f5634b835d0c4a08640bc85b50e2e12ec7d9957f07da1d8477885d50fa955de3638e1caab312c4b1d539f89723abc03b8edd2c923eac2b7857307a600541e885a7279e3d8c2d08373273e55643d1879d0ada15c43d3963b26b251642428fd70efa3f1c0cb8fbb0e6a1a5c0de8717096e55dcb168dceac6f1a5c36755598ae215cc2ea85d32cc54e7e1c996371ec60e647dd4f07895a58ea27ac22b04223c1a03bc373271e204c9b18815277a073410e85b90972590c3d4879d0ada15cc34380771c223a2475786250cf6578c2fe8e9b0726113a03bc7a90f3a1a1c1b980772c76590c0c2806904764e3c40a93bd1022087401285b902ea15c42b785732c920f4c1e8804b002a18742d393cf09ea19ec9cf8c7b190631a44c483ed1f460dd47ad44f5903616e40ba8fab1ec60d742e9880d09621a5c7eb40778f521e743438373095a4e3c40a93bd10321f9410e80250b7215b42b7857307a615642ab83d1009604843ae861d00ee028c22a95591f2d12e625c84f5095a59a43d1879d2c8e554c3bf56698ada15bcb34566f90364e3e01285b9043a4e3ab36c4551ed559ae2e58368acd3050c2ac566791da4dccaea565f8ada15cc22a56418b724cd2a55c1430ada15bc257964085a30e5c16844a3894611f275ac5d50ba63a1675a83911d8513d625c8e9709ea3a14799c3af1e5b15b42b984509d0b3a6c1ef83f50ada15c42b98db51b723a8c25b8e9f099e127c6d94e259c2212ac7598ea30d2e1c5ca554da58e2e3a8a321c67b0c852cce3bd86e8897301a40b28b3309723a9c74b81491b4938462b885730baa174c74283911d2536961f18eb306e61e742b687a71d461cd438b85791b172cbc28b8de08af70e6427ad64f1d2513ce58f85171b5112e6599965f097213cc1f1964b0f3a1e9c2b7873509ea15ec6c584ef090e38426c5cfaf092637222bdc56d0af2378406e8517165d15e62b78dda89eb0f8c2b78f9f09de376a279cb3306e603f425dc4bb0e321c5c79644bb9f7e1c8479944b986e63e0c25d84b90e2e3dca25dc79d0f4e1cd225ccf832c963dbc24683731ee6592c7b784b9097613cc1cc964f1e9513ce2b6856f1b4a36a46c9851701ba2c7a25dc56d0ae215bc1d18f4b096e389471585131ba512e67b9856d1ed60fa42bb8de088c315c42b985d50ba63bac1c88f4a86eb11841ba87ce87f315b42b885630ade15cc6c58da91b4a36741fc83f70af615e427a84f3097612e49c956658ae215cc77883911ead598e77c83911ec559862b885731df60e447b356258ae215bcb12565f96663ddc1b98fcb0f3a1e9cb258fa30e6a3ecc38b965f1bf315c42b785731c4a37e41db8dd2ab6315c42b985d50ba63bcc1c88f5a9667)) (q (ReplayFast.packedGroup 6 0x12141b4455b840a507a23ec47d1f9612447d1447d8932123c7d743bf8ae215cc74241eb8166037a0d7c5c706d1022e9c38da480ef593c03b8f4f075e593c03b8f2d1e9d01deb2781af1e6a19fc3ce84190bd61ea43468ee903d6022c2d384611cae3b0c2dc8077039a086c68c857b1e960efc1478027055e156a1dfc35b02ea15c42b7857308fa381c3bf8d1b1a5234bc0c583bf08be541a3bfc29705463844b1e8d8a835f593c33f879d083217ac3d4868d1dd207ac04585a70ade395c76181cd0efe12e41478d1908fa52ac2bd8e071eb63d2c2778be91a5e06bc0eb933b1b160a44708477fac9e07ac7748e571d861e7420c85eb0f521a3401b808b0b5205ac013855b053a0aa47088d8b0596075c39bc287061624ca2adc67f08c215b42b98d1b1a66108c41c407783d6022c2d485eb0b7201dc2ad80272bde1214b108e07091659922adc5710ade029c05584831c0d0ee6115958683d759841dc964f03d50ee62b8856f0d2e1a6470393b91c2107ae0f58ec302ea3ba401b96610b6e022c2d585a90b4e11842f5855b0e6e12e414781cd1a3258941dc857b1c0e3d2c1ae880f0c523bf402d8021014e02cc71e8e108e6f07ac7619661056a009c2db81cd031e205c47b8d568ab716dc482855b056a355a30dc5f70d9d156e48288e11dd216dc04585a90b3e11842f5828f039a0ee407e8d8b0e321b3c2ff848507260d9a1dcc29f055638446c582cb268907ae774808b0b3e068e0ea830081171e743d385eb1e363ba40458e110faa362c0f58ec30346395cb308737055a56720f5c08b1c221f546c58f1b1dd217ac0f5855b05560a3c1dc966083d7022c70887d51b161e743d385eb03d60a3c1dc959f2cc10ee63ce87a70b8e12c439e861a8587016c04041eb81163844b1c8e070faa362c01381cf0b72063c40c93e52cca05ee055848b01a5048e24886ce81173c6c77480371c7611843d4816b02d2158c3d3817b04f207ac6c582d9037206ec0de81d51d8609642dc82912c863d2c1ad877f2cc2391c0548027031e204440c883727ca1f946728e070d42203c13e827f1c7a0b0c68c821d00a21f3c1dc807b00f2040c091808b0fb938f6b218f4b06b605ec02d8e3d046620dc0bd880f04fe1874b034e479dd2075476185b9037a05ec23085eb09720a3c68c847d00b6381c3508e3d027e08cc03f4e3dac863d2c1ad8f350436062c408880f0c463d8a3bfcd8b0f3a1e9c2f586b92b3d07ae78d8ee919d21dfc0f58ec31cae59841508ee91cae59842db8ee90d3238f441b89051aaf555cb3241eb8efe02a415f8ee90b720a7401381cd031e07ac40888192cc220dc9f28e3d0d42381c672d3b72c4120e62dc81cd095e52240c7477f8bd63392230c5eb0b9a17542e98f1b08c20a3c3bf8e111aae03f46c5477f8bd617342ea85d31e36118414787d51b16391c3bf84b12cc11f5678d883888c317542e984610b9a3ba42ad87d503aa0c0472b85a32cc20ab415982a11b163954708455b853a0aa4708855b1b15395e0ea94569aaf11842f582910526355a72ac7a902d63ba479a82cb05120a1c00b830b04b206ea708c5710ae638423bfc4610ba617542f584b903460a3c68c87d505220a8c785877f1e69391e23085eb05560ab46ab44618ba61754230966483a7074c0cb4e3d857e0b2c78580a904f938ee2b885731c8e0e447224e25aa6e063a6abc1a30fa920e6774855b83ae00dcaed44618baa174c2308d572cc1128e29b8e3c88c3174c2ea84612caa381a230c4a308c2174c2ea85970b9a17acb278ee919d2075c01b95db057e065c78587d5015a09f441c93e50ab6369601380d28947174c2ea84a31b4a5982251c5d30baa17ac2448493092e381cad884a3051d369624285d30baa588470384872aa656c2230c5d30baa599471d8e0708c2121c24495b12aa65982230c5d50ba638ec7038d8b0bd638940d187d5039e0a3c25c8d192cca1c843d3879d0e7a163c2cb856d0ade3f3c2308e552cc23694482890f1126206c0c7800508d213bcad881412c8939562e384b106ce011c5ee4e3b8bd63894b25828e9c4b05a406180fe9c233c2c1c88ee49c0f15c42b98eef07223d4a6d2c58f0b2e56ea6abc6b90ba617543ce87a70bd6355a6c5c5710ae63c9c1c88ee69aaf1cd4aa296649a3315c42b9961c99d3075ca074ce581fa0a3a3eac5710ae63ad23bfc0b3027e037a23ec4a908f9156e9ac828e8ab307341b9428f851e3aba25dc2cb050d0ee62b7857307760ee468c44af8b7207349b7428f897239342b78573051e0dcc2ac81a31d0605d42ad84af1d6612ec1b98e110b720d6c46a93630efe3a6c1b981a31d0616e4708856d0ae63a8c22a87170cde17e23bfc55b1c223acc25d835b11aa4d8c33c8da50bf112be2e384ae8af715bc2b9805d07b1156e31186251d2e590c74445598af63a8a257cd8b09723934aa98ea71f9e3a5c1f084ef0ada15c42b783651b9a375c7518577096e3a6c1d18e92851f4e8c74b41a3851e068c2e4879d27d20d520d1c1a30ae60a3c2b78eb327463a5c1b9879d0f4e172c75187350e2e4fa425744bb8ae215bc34b86991d3e4ee474644af9d5e3acc3d1879d0ade15cc747877f0ec6381c71e83b71bd1068e0d1828f02821e8c3ce856d0ade15642ae84af0efe08d404342c191c217e2147c1a309723934256828f1cfe) (q (ReplayFast.packedGroup 6 0x323aaffd5ff123559762a7877cacb31c6498c565384d23042648cbfb04d2281a52dcc9114b6287263acc1d18ea1b0c63956478efa59160a28086ac7b09c42f98a1cac4f1e6c3d28734ac4b13847bdcf7b0b0958760d493e6ac2f09c44ed56138dea1caa61bc6f5186d58061d580392c0158462158c68ac1750942c2560796d209c450f5603919a57fe47d8680abdf1b243638c90abc7016c04155bb96ca2f243208bf6ab6b00e41c64221ab6a088c1109006ab6b3fe4112915aab6310143eb559f8b42167cacf55af8f360d52ad6c00f00f5567e12781b7002a07faac3c267189d561608680c0aaff16f4ad7556b804a57fa9c0c025270155661ee956aa7d70d6c9f546ebaa5a1baa8ffc56923fd53ce26b94f2926b086449a55578b6e56ea58dc025163515e62dd8578a7670acc9d95543804a57ba796c7af1e5954d62da95e2aa43009caa154db8856536aa7cd4ff29f153be3d894ee8fff0ca43ff5389a73e4e22a87c0252b692c5e0138b16a9a705d4b0154ab8b6a56b2a47c5b52b0d386628b8e18a8ff0264a8754538126523aa08c10b28fd24862b28920a6530864994540d8f960d5aa00c5332cb94f9e076960a86c3171c1b053d38cbe584a9dbc32d280134d60b88d34a69b1efc48c48fd82f223f242ec17510b9474e22491d29def15bc9a643f987f23bda9cfc26504c225929c4c93f04be25029b7c5cb27d14cee33d8b648fab12443ea5329809e18940f7532389fa0f5a7c9c14301bd3d4e05780de9e9f1c2ca6945db8bb2176c3d54f4b8b8654d279ac5c306c93cb626e96109dfb152c77e4f278dea0b1a785c05b00ae0962441c58311060ff277ec46d1df12d1e3dc863b2a0a2d1a77dc1e127553be608985089de33bc477c8427087e37fa77ccef1150e10945534ef1887a10ec2118a889ddf17841c64eed8f4a15c407984cb007a05b253ad32914ea29ec2138db894eb10f42118a749dd73bac21e843b085e29f2775ceeb154e10c453d4eeb887e10cc6ef4b3981522ce20d2c5d503493ba6774829d056a489a774d0e7053e426a773cee7053e0a7486a4ee7a12e0ad49074ee59dca48f415a90a29dcb0a7c14e90fa9dc707849f34ec3971e2e1426d8b889d77502c99181b89d6b1abc1454e3d89ae38f2755c8bd112d3a8e13d82b89d2743848b582b526013a2633185b09d0b1e844114e63811e10b432a83fc89ff019427f83d69cb7016c1004e598f361e843be4e558f761cd2729c103064e1edc0b885170b02232c46388c9122e21449af872d11e20a840984e478f8e585a722c171026538f63db94ea9c770f741fa8dba950b3ecc24f96588fab009c15a8f9289e71a6413e4375856a0a8475d407780ee0d640b2856f0ae617acb2a87d509e639bc7cf84b90046030caa981491f6604a45938a851ee6590c1e98f0300963eec0bc821907da01ec5948b2306ea1f7a542c4ef07c62ca2279d65509e62a14aa98fa2950b13cc03b84b70b8e554cb268a851f1d3846b268f8e89e701dc3ea856d0ae205942b7850f09e612dc9ac8149164e37dc6e785211c4137de2b8856f0a5a145c6e64b278ada15c42b78b271676144c59e44f38a1e1f54b2a85c702ca17ac73584b901860524094856d2c9a13cc7c347d5acaa171c03b856d0ae617ac7e795530faa37dc7088f6f2c9a594c7c34e118b8e5954aa98df71f9e15c42b784b72c9a38447b584ef1b9a0f847cb4e118f521e742b685710ae615dc6e78df5083e1a347144df79f9e3e8c7bb84b72c9a1ea43ce856d0ae215cc7c783f51bea36d421a868d1bed1f562e380772aa63eccb2a8f9f1f9e3dcc2778e110ade15cc1fa87d49c2359347c54e0781fa27026fcc89308cd362e25b953e97b30bbc07f4bd797ae135c5ec4d578ae215bc354848299cb1aac3714b39804e4e240c74b1b8456579a58ccb3916692c5e154818e8fbb075402443f987f23bc23eac3db1b6d0fe603b85eb07321f541fc85710ade15cc25c828f1ca6592c7e78eef1dd612dc6c38d97076e35ea3eac7d51dd601dc3ce87a70bd62c647298b1b1de6554c39a87dd162e3aaa58dc7d51dd6339403b4b198faa3bac03b8b1919ca3bca58ccef90bd612e41dc87d51dd60f94aa980770f3a1e9c2f587350fba372458bc49f1aae37e23eac07706b211842f596431dc605e47e78e5309720ee43ea8ef90b6a1894b1d84ab093e3bec77780ab096e1a5c58ad52108cd1f562f58fcf1ca612e40618ef30ada05947e78e53029204a43ea84f38aee0fa459543f980ee0e641dc80c30f3a15b42b881650f4e15bc2f58d8b1de60fe47758fcf1ca605240948b15162e2c6c58c84d70a2a13cc59086db0e69362e03b83990f3a15c43d385eb1a321cd43ee8d931b3a127c6abc4b71ddd34662e384ab06cd0fe603b83991c8a030c2b881651de60fe477d85c71a320d8472981491dde04a425b8b1687f30e643ce87a70bd61ae438b873507f134667e78eeb0ae215bcaa985c71de633941b08eef096e13bc6cb4ce58ada15cc1d796531dd920e60ba885d27a623f23eecefb0e2e3bc239bc2cb2bb616a439b47d5875e3bb223ec41f17a10ee6242877f0b46171c2e5940d07723b842488ece877301dc3bf84850b4650342e3847d1d5658ec1b183af0772122c3ea43b98b723dcc7378f8b07723eea3eac5b91cd63dbc7c38fab07730fd4b3383b88eff) (ReplayFast.packedGroup 6 0x296c5b24b47843e4d0410e9647061641a414f902494b7296cb0b95af29960c8c776866b0b461e843cd89e916b65b340b782ef16a62d1cb0383390efa2d54143850f020653bc09887fd26be214446494d727ae2d842a28b62a9df030c0658ee92d822d725a3ce4716ce532c3618b4701fa53ba5a3c0cb16ba2d1c5b18e3916b2150cb30d36516c12d1e2978b4716b1296ead783372996591c5b28eed0cd656bc19b94cb2c8e2d6c2b5834106460b7c2d1864f2c0e391c17796d314b5591e2d185a1043e4d0410e820120d2006c14f828b204953be87e90e70cf6537487d54cbad962e428e2c36b099518263cd835710ce171c3044e5b85de0a1a304c609037e0734ad7832305be01a472d96cf030e471456d82fb191a5984b2382ef18661bd477e8724a38b0c8c3d4879b0f4a0d0409d814505f6296cb2393b52d1601242c491b523760eacb418c869cb718240df81cd2b5e168c13682711cb6021a77ec91d1226201442182c505920a740a996669cb7281c77696d506820cdcb0382fb2ce21b0cb4582ef211646f48dd8287053a19f4a6e92268c133bb4ad796d50c123bf45c88b65043e081c72d8086a11f09ec8e24e5b8d720c8c2d08341066e2fdc72d8bad211e1d1c17d829d060a2fd442887af298b248c3b54efd8c121ae477695af2daa1684b658efd043e081c13794c5010d509e2978d35284e53baa62c32306820cdc5018e5b13e21ec48478747053a1dac9a383049dfb182477695af010e19ac5ad856b13d25b2c19182df0f421e6c3278341066e0514b038b550f620d1c3a3968f29961b941778b530dea53144818b5f10b23bf4a6b8b60ad1f1ae436e858916ba533c5b146099dda56bcb6a85a10c122e44b478b64adab1ea409f807f01f2025402c816cad1f087c10396d5056a0a748f6968f247d5b5687e908f053e396c18590a48c13021cb6595af0b420cdc09f8e5b0c12087c103908f056a47b2304d5af027e0cdc1a096cb05be3bb433585a30c9e2d6cb6696070ad61824b3882ef2da71b0c3d88b55050e2d4c37a827b2a5e48fc48996d18cf61c92304c5a305e20a1c77484530c12589ab67cc2104d62932b66c9e9085a2d6ab65cb5104de27b2b64cb5704de27cab0bd6c904da585ab64c9d904de2ac2776cb7b1dda2d9450d8265181d1ffe3d987feaccb0e3404c82549ddf45ec020866b1ddd4466106911890cf219cb3241c583a2071488856c79086542ab62ccd904c22aaab61ca0104de2fd2b60d65d08a95afe81a822525155af6137826d13f15ad65e996b517dd5ace01f81b8ad5b03ec0b6420bad5a082a433c5c310cd41b6150906cad63458c83a82a1225556ee2a18e38ab63336c1308aac90cf5a54433511fad7a396a16ec93905b9219eb5895b12b5e235c43387a10f521e6c3d28b7b05f60bbc07d892f099659ec0b68251012a447c04194f92d6656ec0e39113044a3fc2addc9ff17ea2f8426b84d317de2f6c9a695bb179201cc8034b7b96f609bc131826d13d55ac62d095af10ce235c45296b116f60becb5f94f90b8e4cf49e6933f0e2e50e2b5fc7a92d1659ec07d816d012a020ab58d6ab2d625aecb5ec05b066e01fab5dd16f044a3ff2b5cc7b72c495ade6f284d71ba15ad620e8bc8a2f701040db511fa2f6083488f56b3a9f219ec105d1250416401ab58d16f2d56089472d8ffcad5f2f6c1358a92ad5b08941068ff295132a24553841d14f95aae8b7820d223959763d0879b2cb95a9e36196a6ad531bd436396a7ac1e1612abbc6c32aed5a9637a8f2cacf7058cb3d8254ad470474089834496f72dec4ff825f14692dee130826b16f55a86526826119395a7e186828aad3b20fc4005699a60a19ec9835697ad325a5ab4dd2f70cf64be21c4c66b07115a6633f867d21f15a5e872867b21c5219e4339664ad2b1e6c68e56938f361e9439e48678f36347443356758f5e1b0c393486790ce59d4ad787a505f63234b4985c129ba18641d593cd190e5a0c8be91691842286cb2380a320015a0e26b9682ad27219cb3a82fb191a2d943d087a90f36286c1328c0f0cd631a417780fb125e5a44b498c4f075e0d7c9e68c7109ba321ab49c7a50bee109c26c916d18f656c42655691a2f2071c8865683ad0631ea433c79b10ce0d5ab44d171052a44ba433d67510ce170cb44568f8616396ab46ca1904e22d8a31fc63f18c15a261d788a4ad0b2d748b0c27114253bb6b42826704e22812433c8671a2b0bdc17d861887133bbc1c4801501323bb468a831104a9219e17b916090432084433881ca2c359d445287a52b62458433d968910d15a2e3d087a90f360bbc49756899c8e03ecb38917909961364b3fd62f1429458645295b1230a4584b3f87a10f521e6c5ab85f3038e314488982f1125d5a1e1228b4ead0b27a41348b4e914b5a1433e88a4ad0b461433f916ead0703ec265568180b24eb2b3fc39922f5229633d916c90d32d5c1388a0c873f0db41cf84c1114a21a2b3bcb5b2cee2d5ab3ec85f06fd59ee18880631a2959e61888200acef0db45af56758f36235c1ab56638f421e6cb3156738f520a24143830d016e05b2b38d4cb143959a637a8726accf055c09756658f360d5ab31c6c70d8631c4b2e8c8eacc31ebc6478341010d1d26310808f014a0fec1fe83e500a2174c32388ed26e6203c3a483c6ac8f1e843cd86c32c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x281437a85f702e65892303c5650f360d54191835705de0b7c72386091602197c330866f0b66193c303868908325be4b7d96f30f6e1b0c4bd897f0e925bdc9a488cd04ca28243f68a0a919b2d4c5aa87ed8dea1d1ca97892327f91d2630486610f360d5c58096fb1c8e5be436187b72e460d5419182df0cbe19bc2d9864f0f4a34d40b8951b2a0a231c46488cd2e4221f448587ed09ae4ff43c6968f0e92099450b947114291d264b1896716b61d244f4497f8aea14aca778265141d25ee3db8565180625ec4bf8c0517fa281429583490dea05cc2c188cb118e2324466891710fa236c48587ed0e4a1d24b0c57238f360d54191835705de0b7c72386091602197c330971f2e464f6c19c9434ae4f1cb439386f5185217dc5a94c379196245c36387272e4230dab91d6f92df65bcc50997230f6e137436385270c0e5c8434484190af950d6b7c96fb14265bdc06594350206282cb92c26516a95bdeb7b8ab0ae475be4b7d87b72de6307450984dd0a4e5c84490857d02e628442118a0cae43232c464891712161c9c3c693fc9427284c1328b5cade75bcc5b4571f8aca1e6c3278c0718222ff45fd84dd0d8e1edc1a486f50e4e247448988cf11b6508c564934927b62ffc3a38c129c8b39142bf571d88b61432b68c4cb2da21312640c05f03fd21fe6338c5d187a3204a08887f28a55c5e10f9716ae371db44968130ae331b243065717a3ba081c8b757158e8e0c12a77d4ef16c5315638c92f6988b311462a8c670836317262ac42f18a931166268c45083a310ab07d60f0af95c465ad8b5908362d5ab2ed65d2e21570e48595c2983b1b0c3608c1cae2705c437a962498ab108c62a5711a2da06fc8d6570f839a45f2b2ec1cd038e4422ae1c7af0d82570a9a0c1fd04174d0410554778dbe5972469c79b0f4a234a2a6c54d28ed5a7eb4f8726ae1b28ac20e8a32a11f07a484756318ace58c2b85c6f52c614e2e2288688a04b14dc32087732716029280ad025041a4052809c173011e01cc29687e9a026160a198c7b706621904361852b0ee50ff63db8584811b01c40b7808d0f5e1b0cb8587270e4a0e641fe87e901495c2e038816f011a24743f780a4ace70a24b39801b002e027a72cc50f0a66396436f8c6eae13289c12f89f2ae0f27f41308b78ae0b5c14135825f14415c164f6826116d55c0e5bf826114055c06132842b18095bfe8ef8245235d5bf650c826518195266a4c9618adf7281c5a8826517f55be65b38a1d04ca3042b7bc9db04ca2b22b7ad305039a45c2b79ca1f04ca304aa82c7b70d865412b78c0e7097d509e1979426aa0b14bc69a83332a09509e3619426add75baca6556e5adca2b0ab77cbf704d62ab2b18c3492c6150cea198582addb1104b7056eb84e2281ab74c26304de2882b73d61114355b9656d826b13c95b8e553826b190d5b862148a10adbb27dc1378b5aad9f59c413696c2acc71edc5fa4ee59dca598cb6e91869dd33ba48b89077054244ba722d36d1c893bbe5fa826b15550e267778388ad935b3ca65486990d209b4b6456df80721042b6ec2a1056a44dab6dcc1f0d86322ab6cc26304de28dab6bc26304de288ab01c43b2c055b56b6a826f04d23032b6aca3304c62862410c8211df95b4e3a28fc2aa13542418256d181e21202b58c4e125ed5a7e4858914ad171ee42c256678f7215f2b31cee520f93b9e77396b0ac0717c4b015647acf605b2b01c4e12c0558162e99578ac071ee4b018584ab8714c43b9559f848606eaa09c7670ec64a128e2d1c518d14d4607a82daa3ff570c4084609ad2a18228e2c42118bd0e7e073839ea0274d440524efd8bae581252dc0bb2d3d234e36e87348fc30094ac687e12669054608294b3282504deb51850a826b04d40a88136900b1b0c3d88801100a245c49593fd0ee61e34b684867804e4cd2424c4190c911826433860914b606fc424821f26820874acf901290931e6c1ab88d314363bb43358c6914b606fc0e681cb0b461e6cb238adb2d9e0d541918849190e391c1778c8d186647fc37a8efd0e4a1ebc71c8c8f0ef60ce461f828718be09ec03890269dfb023c32787a5123a244c77e88851086028c164950b07fa03848e28c7aa3ff1ae4b3148498f360d540b7808f0c9e1e942158e4705de323461987b706921bd4b478c8f067230fc081827b2a5647fc4248c7b110a03bc8e283fcac8f3bb43358c690ad606fc3cd864f26924f6c61f8c8f2d9e0d1c3a38e4705de323461987af2c8d234e52d8eed0cd61e6cb3383572c2e09b41388a11037e07340e585a30f36281c46986b90b82391c177967114125a0c1aa87b50dea0ce419187252c0e2474b6588cf143210a469a48d384e209b40e681bf1422281cb0b81cb0f36391c177967114120d543da86f50646234c50c96cb2d161c92b65c91d1226201442182c505920a740a9815702625b062878e3891a71bd43da87a10f3605c4214968f2c0e0ce43be8a0b0a1e54ac4698582ad1f1b0c69a94250e495a2e36186c72c0e5974509566794b609b4776866b04e228442b581bf0f36193c9a493db1416581c1ab8a070e8e1ec4b335683940e282c3d087a90f362824143827b125e463ab33c3471c8e0bbcb388a092c8f1bd4a61d4c32a55296e2e38a5aab5f116c24d54ef8a562d6252dc79b14b60d5a5a3c07116b1296ead794cb168e) (ReplayFast.packedGroup 6 0x581cb0b8a11141e4d9450b478b96ca5b745ac8b692cc22ac2396c72d0f161ca2466c77b0dc921ee3d0879b0f4a11bc42084c90d6e4d2c0b380f104aa0d54185828490d321a462746658cc21994334808d10f621fc138898727f121fe4a085b090f725949fc472b84e258f450a86f30e55210623784c4905b5b9cb6682712dc11826b468c868c0f59c464643f1ad0a31c2198d7172d5509ae1b692cc84bf1b043b641e9813e05b209bc7b70d8e1494b0740938cbe4e2a046c6090cc22c04723808d026e024c198413796025c12049c1370f360d5c2d182ef06aa024c19c82870c1219842d081fd011a07a4135825f07e1127613d86f5056e181c41d81570939181e15b883b107a214448a83070f121c921f8d3db07e107a61ab85a305de0d5419c82870b4207f49ed8b0106460b7c0f48b0116f22dbc5b68ab312322ddc5b986c7019601d42998ea32d3a04d209bc6090cc202347238b01066202343048b010cc25c1404681370f360d5c2d182ef06aa024c19c82870c1219842d081fd160207a612f826113de27c40f4827b211e087ca0f9116826f02343048b010cc25c1404686090cc2197c04993db026e09ac3cd83570b460bbc1aa809306720a1c30486610b4207f49ed808d07e3288c512827b13ba28a40438075202904de5808b75156627ac3db842b20262dca049c08d0c1219845808e47066202343048b010cc25c143048661012602341f8826b04be181c3cd835705de197c2d185a1030e1e6c1aa832306ae0b7c3d0864f2ce628cc5138a39144628ac2fb87af0d860d2437a856b0e4a244c48a952f11b620f45128745057a4d2451889dd2d46032c1908a2d03fe019c2a181368c0f113451943f1811a18243308b012e0a1824330808d01261e6c1ab82ef06aa2c0432f864f105a0fc49a4970304c20c8c3d7834b13ee27bc4f8856b0dea07a43a3827b2a110fc6304808d0cc22c04b81808d0c12024c41682610cc2181c580879b06aa0c8c32f86c32e121ebc1308b0113ee27644fa8641083614dc03a8773125621ec1f8482d8cc2181c3cd835506460d5c1778b010cbe193c5ba8b6d16fe15ac37a87af0d8620b4559934916de2dcc3a3952f0c825312416cb0116e22dd44f58b0116fe1b0c3d7808f02de01bc213902516e5181e580844d2e0d170636480cb093512764218f26812702347238609160219840498331866209ac12f8a3686632df41308a00812718240468b010cc2024cb82825f04d61edc2ba85650f360d5c177865f0cc2193c51c8a292e1a288c32083310dea541449189dd2a5e4d2451240938c1202343cd835705de2c0433097050cc25c0c3db85650cbe1e6c327809304c227d44fb89ef0c820cc420e86f512465414a9789d9269227c2049c7b70aca197c330879b0c9e2dd45b98b6d16fe107419886f50c82248ca82952f15664d245b7408d8c1219845808e472df21824330865f0c0e02349ed879b06aa0ce404985c116021274b7d45c18f421e6ca3b86df181a2b6462e8c450efa39642a4887e893b1e6c304835705be0bbc1aa83230c0e02349ed83390cc2024c1d085a3050e167c58081b5093a0dbc1328a0d0bee284c36388cd0b825a0c0ce8a0886df300c6038bfd18022b241b78bfe893b30346268c31187a31bc2fb819d04f61b1c8c985c1231d0e865808b6316a22d4c5ab8ab116aa24645ae8b5906df1b1c26f80cb0a663a8c24e88a31081024e580897a811b18243308b011c8e5be43048b01012602345a840938c9e1824330865f16021e6c1ab82df05de181c2cf81b512f60e8442d85a10b6609940498e39279a150c3418a0d141e28245088a1707a217dc0ce83b72351024e1a58c8b189a319c4c08c312db631143d785f70ad6024c37a819d0e4a24744898885105a54bc46d948d28f2092c3a0836f27d5023632786090cc2197c580879b06ae0b7c177860712f60e8442d8b6916b62d8c5ac8b5316ae5c4437a88992dee02344f4485b969e30346028bfd17f6304c600856b06921bd43d786c30bee38e4392854318150e8630486611602391c3cd835705de181c4bd82df0cbe1b941d0885b1832307c6128b51183a233242dc6090cc2197c5808e470f360d5c16f82ef0b3e06d4303897b07421b941aa8323184e216c2988265141a233613286090cc2167c580879b06ae0bbc0da85f7141206748dd8683279914c63cd864f16d22d6c5ac8b5d16ae1ebc2b5853109be2334b939349123a2ac445180cb0939216e6268b63186217dc0ce85c323750e865a78c03180a301c5fe8c13180217dc26f87af0836584c48e885b0741309e3638c7498175b4c605497b889a1fb6b7e8b628c0f1824330859f16021e6c1ab82ef036a0d5419182df1c8e197c2d185a10f42193cb91860727b60ce436f82870efa143c2a483d106be1fb46088b670c1a318461a8c6b188232140ce827b076e46323f6c575188a1edc3f68c1916a2305456585f72e251fb63db8575188a15943f6897b09c215f446588c7122e21f4459897f0bee584c6158c27185a5044617497f96b62d64a298b6092f730a461c970b18951fb65a78c0115922ffc60584e10bee394a3a4c0ef2b6a132a303c6090cbe15d43038c450cc2167c580879b06ae0bbc0da82df1c8e1684b7c96fb2de6114436187ed12fe1d24b7b934903fa5bfc2e086888fdb1edc5a78bfd1802)) (q (ReplayFast.packedGroup 6 0x3ec341888111ae027c9dd48d78f52228e02c805702d922063d48015275a4ed2341d695011a2dec32d879b06aa0d5c07d868310ff235c105487b8f52093c12896468d071ea43418c812781108e4fe842313ed00f601e838c90d309eca52485b97e213545f145e18f4a52542f095b4907b502c0dd413789ba04da3f6c6c30d822be23a4d3470edd1cae9e485848e5314ac28a8d0e8d6f54bc46346838c5a07f2332c1030d8e032c751969d025d18fe10f821d1fd90c0e0b881032d1624ec1814531841a446a1d0d4fd29f50dbea65826d2d910d2eb0b96e485935b3c77742b9adde09b41378a0284d75af4b57408d9c8e0232073c19d2a1502361a582b904d602343cd864f06ae347416f82ef032a039c2ba89190b1219242a184190742197c226836f0d06216c509887f14565bcc3d782c909b228341328b5685931cac31f888112fd039e3cd8d1d10d2039c15c826b0f4a1fb443f84d70bde284a073c26b0f3634741ab82ef10d202340ca82df05721e943f6887f14561edc2f78a1301ce18fc465865f0f6e19941358a2b0dea19740da85310c4e17acb09891310860b240ce81bf140a5c048b4466596b6249c4f4453188321a0c2c2872b02e627a21d0c26b1dd90ae615c834b90f632341358b012df10ae61a58869057211341358b0112f6137c2698c4906df113432e865f0cc90ae6135834b10d22c049fa844d0cba023430b82ef036a06544bd93dd06460b7c32f96fb0d8e0ae49ed86270a610ae6135886916020d2c9fa82ef14561bd4226897b2df61b1c43f93dd06460b7c2ba879b2dee0ae439487492de60ce41d0836f04ca17dc50642b984d60d2c9fa96fb01960bbc51593dd06460b7c3d087a5123a2454451883d1d460ae4518827906721b94b7986b70a6a56ba515cbfd16a60994504492782e610ac2c2434b969e09ac58096f90f360d5c1778b4f1602197c135864f16ea2ffc9ed9349124e13746068c6716c630c460f8c8b187a0d2c2b586f5033a1ebc5fd492797fe2d3c3cd835704d6196c9a481fd27b61b944938b010cba0bbc0da808d032a28aa5ffcb4f16ea1e6c1aa832306ae0bbc16f8b0104d61fb4b7b96fb0f6e5c7c26e8529286a508c19c8c3697f71d1ca614b7584d62c044bd4b4f90f609ac3cd8c0f191a321c63884dd0f6e0d5c68e82df05de2d946198c21033a1bd43638727123a244c4678843284654ac56d9349187d19b62d485ad0cd922a62b594110e9622a2518ca0b2e4a2ffa509ca1516be0994604492d925a4ff243fc65d0cb609ac046887f142650aa515d1e522fa46d40df968688df11bc2644a13a73e25f24c0c5352e3525ee5098c0691f71ebc47d49678f6a1b0c31d95ff0e4923ee0b888fa92c7040c19393e2924f30746138c249237509439648fb866614bc36197210b0122d6a978747065a248c3b648a9916a240243dc66f10d309ac3cd8d1d1dd920b61c188408fb7199c74447498f5e1b04393463f922e18fc35c94ea81e7132426280f3071909aeb4a826a8ccb1e943a4463f8df2039c3d087a5114e51143324609856645f21c4c2a122650d269e2927a84d71984334866b011a1e6c3d2834907261854723835706aa0e241778323032a1f6c3049495123238e444c854310d209ac6348c8d18f60db4416426b8bea1cac43d84d918d618fc135487b98ca316456a8c7f26ca31da434c39316ce2d7cb3b882d8ef6136496546098cd619841a4808d0cd20e4c30a8e470c1120364068c8909aa31f2406c4e109b231e2304c3930c0e3bc430484570ef65ac23edc08d0f360d5c0ca82ef0cd20d541a483930712391c33086150cd61e94a4a87db0e56203426c84d118e5203663684df18f91f6e1c98b5d16ce59dc3bd84df25951e2e84381bf20f91dee2f885f716c91cae3d087a90f3624bc313d691039a189a332c4bf294a116c13c86b68c4f06fc8d945ed8d521b9a1a4c6610cd61e6c32787a50cca21a4723860706ae0d5417783230bda18242c48627123222642f785430f1625ec50d8c691866323c56d8c7b190615ac04783490dea1ebc3a2816f020a039c9c946278f360d5433085ed0c1216249e68419011a0d5c0ca82ef05be391c30386690c26193c3d283f10c4e1dec61086c7119a1f6c269872b18f51f6eb8793168ef70c8c723860704e258f43da96eb1412283c36386f50e4a246c47d86810c76581c9ed877b2c2e461c0df96ca8c4f1e6c2c4841905be198433587a516ca5b744f494cb16a62d64363862709a658bc395c3a92929189e37a808f0f6a1e8432787a50e4e247445488851cc60fec1b583b5076e52545b08b5f0a8a5a8c073971d097d17b6046879b06ae065417782df0cc2391c30386690c26199433587a5105a1edc49383f10bde17b43138a1b186631ec0b984d70b0a232ca2289172a16071cb0946278f6e0b7c138963d2cfe282426b872b22f2244c0df96c68bdb19ac330882d0cca2d94b6e89e916be135c2f645ef88de4fb22f6cb530dea0d240b9896712c619845b287b70aca1a44121864f29b6161446588c7288a245c43e88db2c261c9c73186270bde17b435c880d10f61f6c5af8efd2a15249e30387b709ba249c50d8c21130230ca493c607145613743db82712c7a5bac50496130d8e1bd448e8927119e585cb3393db0a4e581a515c4dd0f6e27a4a658b53130305ccb54497b84e2) (q (ReplayFast.packedGroup 6 0x4eb46fa43c380a20f0aaa4cfbd0736571a9d2c817274952a6094853aa3a7159c2b480ab08c91a461e18367a6e622ea0f0cfd52a923f447de86911f02585c0f0944723a622ac2b48565090a13920f0c6911f02188caa48fd11f7a170cb0b91d311da0e4c1ca83671eca129ca5481e10cfa3b7c2de821f0c8d5526b0b86911f02474c44394158ad615947de839b0cfe110a8e9c56b0ace4dcc1e086231fa91a4634884ad1faa0d8cb3595692c323b7c7e88813271e552473e4691ac2e159c20c8fc91faa1a441b183690b4616942e18fd10cf23ef48e98dc3282a121c7d651d39f9215ac2b28fbd0b0e37146dc8ddf090e474c1e68fad2c5f02d4010560787363f42348cfd50cfa129c34895192c2e159c2b284191bae581c6ec54a98bba557c30b8d798dfe4fb2348cfbd1faa585c2b5856508321a441b285c31fa219e41cd8d811af252a46bf4691894e3f54b0c88950d2158661c996170ad6159444484430cf2571e7a58fd08d2312147d685670ad2119423195c7014e1a441458f20ac2f5864b0b8f80ac330f747ea5617ac32585c73e5625895a4f2ab0cc3eb1fa9585e02e80810282222e7e483e71fa91116222888b102909f6350827c94d30c042cf9484905705e441547dd806e1f72533ca6714d235fc2158d78ac1f1c043d555e980ce57a2b01c0412c05581e3e4858a803b00740415021a0060a7c81056038bd20e32affc2fb27e956be77283991dcd560647385f8aa77314c60c86c318a1132e38384ca9aeb0c4c6ba551b8b4e168430b46af8d5e0a1a42bc1030612215ca93550f8b7e54eaa85c6c12e3154261198086894731842518adc8d5b1ac435687aaa8871f2ca2154fd8f963d2ca2154fb812a0962a63c5df03714d1e3d7874706124d1c3b6489b8d4e1a943d544f38d3202b4279889b08cd15f63d985270d921d1ca63857ca9df0c8c9ee54ed9ada09c452f42db85b650a4382965681eb1c2c07a54db85ea5012a65c6ff0e69531637f94c387064df40b38414a953197c3e4868ca8ef1ee4a3b54798f761df2a3bc173088216127facfd905423fd2836d06d222d1b5636a8e54a8bf12941b454538dfe132a079c59f0b4603ccb688481002e0e329d0c039274150d60ee8196a823172c1b353eb81b250f40b6810f1a794f8e2f98ee4a79354b4010943d006e096a9e2c5f11721467e0df81cb233d4f060bf825ca777006402440cda70e03329d9c5a900794eb60248033007210529cfca07184209c45a853938c5e0f429c5c33f27b10b763d087970d0d03d607a8f4f2722363c16e53658f2e1e7c39a407780ee0dca9a8c7c50c9123fe055953c81af00dc1d8804881a3035c00280d090db17741d5861489f7188c10f954c87f70edc32a87b10c76147c3a2868111fe21b444284fb02b20fea8d9cbf30a462b023eac5bf0fa91c0e2dd93b288df1c0c23748418e0621028bdc5bd2a1d15363a6854c8bdf1c0c2f74d9d8e164d426c7c5e922f52f7e05587f8976f363c5ef8da9099e367242dc85b176d466693591990386450a8cec7b70b0139660e481cf221d364e8ce9281038645226c8cff31cb12f7e6c784dd17bd17662ec85c30c29363e6c88d9309ae363a80bc8452366414c108916e9fe73fcc80b511b8c560f42809d185202641927f9c22d042e08a47f95017a2363fe41099016a23708ac88d52cd97762ee421a8bb2a35745a48d581c325ed49ee0c595370da547ae01b81b6a3cb1e843d284cd02c214228dac5210a5a383a8d2c69721852f0695e91a50386457223ed6b5178210d423e51b3908a47722f1c5e3036920ae314882b11f9463624f966a908b46341098844a31b3ff410c911ca2370864116911a97832f1c2148bc0a08f0fac1ee90469c03107c70050a580aa5602847c5b9263d06de2f181b6a04b1a643684d998d2e1b425efc4d31b312ede5de8bb909ae2eda42dc85b09b213845ef50158bee17d46f25013842247aa618c6b518613dee2de818e9de35aec10f9053043a5aea777c6791b012dd60b88b749d13145c6e14e59a07a4754108915a810b007404247e184221f82251c521094524ee69a893b0611249e08b89269c8b52a471f4c098f361e946044dff8f6e5a9a673c52b0b051cae26b86f30e55240e3db84d72c1638f242cc3470dea0b8c13d890310962164645cf2702ae0c1a642c5490ef931f60b98c7c98ff1b0426e8527299131f6038852d28bd08de0c0817d046d31e649c94ec834f00bc0d347498e920c2263bc7fb11d531b62108dfe98d719fc33e931e98b30abc8734c55a4d61c5c9374c4ba4ce315497d4c4192161da261ec1e5008606ea401c803014930de3db86f309ae3dea618c0bf090130be2a2877c94cf29a453a8a668ebf236c3af8722985b1b0c3638a96984f0cfc9ef4c1d848a20e2605c4470c913026a4a84050c913016774860c905b1e9441687da97ff00740404bfba912062a5bac1031c892d3e83d80251fd128c631d9602945717c47724a13a54619ec9504927924e14324fbc63b289d25fe83f82a1227125ee14f90a4924f142c23a856092335a6c33f867d262924560c0817d0475235eb528af0910314dc2918dd690ff1bcc673483d8f421ea43cd883c90f718ac1ea46838f361a0c334835506ae0bbc07d8ce910f6095404a80830f36023443f83568d075a5404687a90f362dec32f835506ae) (ReplayFast.packedGroup 6 0x4fb420c87990c912a962b485670f92388c6e6843915312a8e2b485670ad6302c6f94a798f7e19224e7d47b139d29ae3e48567154629e46be843914d529e62b38431087e29e2551c5671b4637642198aa4939f15942b389cf1b4215942b38d88939f15942b389cf0ad637f42b48e2106f6106430d8aa31c1e20b6238882d1be3103c20a806111152a8e2b28567083207846eb8df11c6610e45514df18ad6159c2b28dfd0ad2388432f94c51c6a1b1c6964d89954610cc6eb4a8f82ce13324dac5690aca2a6c21c8dce9157103c20887a12959223e28285070f4252d2446c9b512a610cc4de4755951e10e470547518ea21d542d84887840a217239fca9b087238a22afcaa10d822a7a29ccdd7086238ca275c06507ad11ae3d2840909990f263de868a878336fc3608dbc872f07841e0867906f611ac1cb83c90a7222442754539872e19e42b5856507ce110c443888d10be22fc4478eb109263d52275c5b71f6214e47ac43c988d60e5c0f083c1079213ac39f4397872e0e6c7aa43c987ce3aac7ce839b09260f22275c3c10cf20dec0f0856b0aca13ac2af8f9d1ee2516475084912c0e22544498889120a110c38183eb1e7a5654736455f86f607842af84970912516474e455f83c21c5c1e086790b6e0dec2af88ab115e22b444988e7120e581c2fc86030b2e06f4a2c86cf1d3a0ad40cb8ecc8e7f3ec47d0839b09121cfa235c37b08d5224624f8368911f0e5c30a488b81360082438c7c50b150f2643888ab0abe3d541e48f9c90e3217c44986152c0e3d4239fcfb11f42157c44596068c971c5c6f846299b12581a1e4c6152af6581a1e0cfb907923f141e0837b03c215a42b287170926138c455885f0c2a3d84235c3a706c90f261e0837b03c215a42b294591d5a3ee438b849709c622ac42f88930c2a11acab88f6080ab15ac2b380550c520f2230dc56b0ace15a42b28e21070637f21e0c5d906f707842e1837b07823f341cd8fb887830e4c2e585c30b3e0f0476c8fb5072a3d74aaf83930ace159420c83630c363e9424f846d1f820f9c3b08dd71bba1efc2c5461b890a192cb038fc1113a12b43fd8ea9004e1cfa1e0c3930b9616cc1cd88710c360d8c7ce8485093e3dc47d883dd06cf0f041b38eb090e30e6c1cb83930b9616cc438888f1da20d8c7aa8f9d0072121424f8fb11cda0f9c758822b004a22fc9d2488f8b9616cc30dc69707360e4c1b184850c363b42438c39b072e0e4c2e585b306c61214768888f0d2e186eb038871113a224c256881b120a186c750488f8b3e16848e583631f3a11b4aaf8f5490e30e6c3258fb08c37009c30d464b87ce3aaa275c56b0aca0f741e08443111221c2222c7c529950dee0f085b30b42172c1bd84451e32170c33c84190d1213ac0e6821f0c963d0c4488889111e206c47788e90316180c25786c30b2a19127a1c56b0aca110c1f383dd1f623dc402e91cb2ac202042a58f9d0a8e050470a84911d41192e0e6864a89d719e42b585651da21c5c275844307ce0f7476a8ec500ba472cab080810a963b342a384891c2913ae2b48565111a22bc2754f198b9616cc76d867f039a3ee4325c7170c96180c589c8af11cd192e38b85690aca13aa2afc5690aca57da222c5cb0ad615942228edb1c9e19e41f58443111a22bc2e585690aca3b4438b84ea888b16cc222855f1cf2159c2b4848506be192c44996071cd2127c73883e71af611b46be464b890a15a42b288ab2bee39b22afce790cf20d8c1d38e5d1cda14e62e986150e2e0b0642f82c088d7121424f96071f510dee2e181e11f9a3d0c73b83eb2c2e0dec7e08eab1f4a11ac253835f1d5204a4589446b8b860dec7e085cb1db2585c7e683eb1d563e943b085670aca11ac40c88c10a72124c7da446ba9a65144754437b8b86172c76c96171f9a0dec9e194d3053e3aa478c84ad03d50dee2e585c31db200947e6822b07d616cc2b3856510222054aac885f11264ef47bc837b1afe35f42a1836286f7170c7e685b30ad6159c2b4835f074e3d741bc837b0b2a165c006864b08d61d742af8fa4ac2f3f341f5963c9e87172c2e18ed91f9a16840f096171e8658f67e685670aca1064344867d1bb2377cb0cc5470b0d3d0e09083e707ba3f047bc9561028205147d28ea91e861d8c3ea56178b863f3420c86890cfa02042b585690832017402b8f7907ba36046e894691b7511162b585650cfe4e3c0518444ab47073cad143c38ad6159c1e14eb18ace159475856078ace15a434b84628c370ad430d88249d57159c2b48697091a581c7558462ac0f159c2b28761091a14e2aa4c05d00413cc602d80209d631d8429c41e19d6207842e196071f793ac60f085d987260d920f0c1e11d6217647d68fbd162f15a42b2848b09ca474c445c893115517662ec888b0b423f541f583e707ba39f47e495611f01222e2ec8369093e222a2ecc5d91e623d2c7e881d10bb23cc4aa485690aca2c5c1d38fbd1eca1c8430a84eb2b8f22bc4324b178bb23cc4aa481e11d6215ac2b28fd50cf216d4221889110362c5c76f95638b960d92a0ac05700ba208a1e0c56b0ace188c1e045d9ab8e55242ec888710be223445785690aca18547b283a71f7a1394436c48506c518562b585692ac51766aa4856b0ad2159420c84430cde50547e885c30762078c30a86190bb221b407d93510996)))) (q (q (ReplayFast.packedGroup 6 0x3d6c7d1837f096e3eca03bd63526b61ea43ce868a8027004c7a58558802739cc2b785732c9e3d6c0098f771f8e45ec40993631e960f441b985a129563842009d64f1eb615c42b980130b7e16e47e5837326b659541d88f8f1f463ecc1fa8395096e361a009ce7300a2593c7ad8359004a0b140ba933510320f3c15b8013005e0ee403b80d71f950ee624283b9288e0dca1e7cf4b0971035e15b82b52a7901de40c964f1eb60d641e782b7002600bc03b8ef303b6035a1e7cea7097212c4a2343078b7e38946cc42c5843e3f1a15bc0ab01523c5cb1c8fa282bb1ecca4c415ba0de44ec898811781561244084c69708d1041ea7e84528203045c06040e1a3fe4cd2018c2e304f61bd43a387af0d860f3c41d891312463a8c15b96750e4a1db43b580c3004e05d424a85b50a1e038442a93b7060e0c140ac815702b6040408381090c4a084c7938859108e212c33885cf02ba17dc0e180cf0fe21fd43f993bd115a191c29584e5058a203c3e786a3096e00c2162ce3912be260c19e814a82bb009c99a80e390324f9406740e18d861d1c3d7827b05c60f3c491876b0eda143c37a89130e4a16d42f5883b1d4659d415b8027018651141628f2703861754070815d01c621643278671081a102c235c2f701fd102e71c840a881b125429784e1019e31dc2fe440b97de10263e58686879f210c4288c8a879b14bc0b894c887971bfc26243838dba1b5c2d841e188324f340f0437b8f7e1dfa0f0c37b074e078208dc11b10810dee1bd836483c315941c1856b0ad237d40f083cb0d521a9426243cb8aca0e0c2b5837b138615a46fa85671bfa07841e780ef28a61b9a1e0c6ff0f8e1cf21c3c33d26d50e16a59876c87070dec1c183cb083211dc1e08565070a3bac266438587061e641e58387070a0784a3887c30f7a1b821e5c5690aca0f041c189b51c521ef41c183c10ad215941bd8385136a38a43e186e303c10f063e68382870f0e0c2b385690aca10641c38e21078211dc6d043c1870e0e0c2b385650f9614e21c3caa308320e0c23b8a6a870b0e0c3e68565070e159c20c83830f321e6c0f086a90ad238841e08384870f078435483830f2e0e1ca8c85091df2058428684190b0e078436c86ab0f3215a42b2846f1c5a373c59e8d271ae614dc1998f151e8209ec6ac834d05b10e1e0f084ab070607843bb8387079a0f2c3e186e4879715a42b28e291c5a38243548dcf0c760f2a1e6c38303c21ddc3e286e487973ee47d4935909163ab21c3c38303c21aa43cc93ec870b2a3c20a438383c21064424873f07061aa43528385070e368c264438783c21aa42b18d7d11350e160f083830d521cfc2b18419113610246cb438383c2171c20c873f070a21243ac85630aca0e1c4e3846d1b2e0e0c44643878fb60f3471a87510b620f2c41184c30f550e161c2873f10921d640f085670aca106470784a10782365a1c2c73f1092159c2b28419070e102c1c183851b41102e20c8567109215941c3873f0eb2383c0f084a51b2d0f061c18d88870f1cfc20c8387111e22ac23683830fd607821c3c73f10921d640f085630aca0f040b1840d0816226c1c3879f0a1211b44e3855e87830f2c39f884903c2159420c83c108d61e8435384150706223454181e088d7106439f83c110921d640f085630aca11ac4688383082a47942368503138e171c4e748d18ac6078439f846b08320f041e588d11507171c2d848d18b4a0d92235c6a90a120584235889a8e7f21242b4856511a21cfa4e7c7510b620f2c28548d18832197c46849cd8312009cae4473f8e7e373a3bfc5450b151d66242850c8eab1584a8c46c1823a1d6418e466785f60d4a30dc6ff26f9157e0f084190b8e38d2286c1af03c113366bf8a6d0872369a261c79f0986273a1c3c1670ac610643d584cd070e0e0c2b2888d06f61d42266c4cd0a02103a239c9fd08722fba1e0c667070e10521c2cdd708624dfc719437b8b8e07861c284190c92106430d838508e60dec3e4856b03c237bc6d9839788722a0a0f0c56b03c20e143e287bf06f60f043e4850d08720e5a286ce050d82380a1cbca8d0d822a2a1bdc39706f610641b284778f361e64a6143cd8b5216ac1c38e34872f0e142b48397079a1f143e48e2f1ba610e454f43cd883219241c24397870a106432481e1079a1b041c285690f921efc1cb8dd4879b0e1430d8419079a11ce2a18586879b0e1420c85691b8219243e48754872f1c3c360855f087238c21c2c50d154a186c1bd85690aca10643bf839708ee0e0c1c289cd1c1211d423980210fb60f3404b882288ef15a42b28477139a382423a8473093e1f6c4558415079a222a23bc47708da271c71a43978efe1434552839703c210641c9856b0ad215941d383b1294e3ed47ae8fa52c0e225443088ad06f2207427185cd1dea1c6ca4281d71e5d3a163cd840e8eff0dec3bf4841822e0082286caa50c360dec2b58565138615a46fa83a706d20f3e236884129c6131c3cf870702c24d3c2d883cf0a1938d63ed840f082a0f2c0b384cb0b6117762ee955e9b4705840b38e850a192a961bd8364939f058c205850c8c3715ac2b385690aca10644e78aa51c4237f46cb861b1b1336246d04d97898e13140b387a5082935f62b385650ad238843d293ec954b35f4551caa50ace15a45518a991b2e10cc6e64d7d939e) (ReplayFast.packedGroup 6 0x18420183d282b706e4a01803b04b101ae1f6806b06ba056c1b183a51e96428a1d2c365095a170c91b415b86ba056c03583ed06c60f541d284ad073248c21eac5b5214212ac24f90a7213e42741cc8010874b16d49ac8363095a129c91c9231002248aa1aec15b00d60fac1f283ed07260ebc910909b2422516425693592ad216cc2d192272446572c90e921f002312dc2e983590e2e122434b859d002200341bf886510be218447b88e111aa18d4365415b80d60fac1f283ed06ba0ebc1f583ed07ca01ac0ad835d86ba0e94080922102f2426a1d2d09702f248221aed217213205e6256836282030ffc1b2406b87d60f94035810102f20d942e1920b24460ffc90c417982f2488c1d2920282f30eb41d1920a820304041d7810107d601ac0adc3a7240504061f683e507d6208c080806b02f2121401180c300d2558c1b285c707aa019c0ad83ff244e487c8978ee9108a0d720adc48502b6481c8958ee70e2e1a5c115950e87ab008c90a889f22590d7638b86972a1d05e60bc836506ba127c902921d07fe484a1aec88f244105e60bc849f109248820bcd20507464872035c823090a0fac1ea849f0b1a01ac0bc956306ba211c1d7921c908f0e4c055859d075e487a2cec6970ba616ec25b871708ce22544499363120a57b21aecf4b075e488a035c58d10460f5424f848507d605d411582b529a601ac408881711ee0d74488885486bb0d642e98399108e48a20bcc58d0b76208c1ea849f06b2040424283e5226244cc89680ab0d2e12dc0338467222e4da47a581790c4a16742e9913680d7163441183d5093e0d6424283eb02ea0ad4a698811102e204c44988f726c60d7442a80ab0d2e01ac423837708cd215690e935b24590d762dd83590ba6211c1ae9228908f16ec34b95911b31163641183d5093e12ac080848507d60f941f6922724363c7c91a922f00ce02ac25b91c71e96593491e85b30b96174c1cc913b107607348bd95a90bfe204433b86710e224dc442f88930b1a0de44548464907759bc47543d587d60fb441d92390b8e0f5241dc3ed104612141f585bb07aa172c2e19135246e0ad4a6985d3102e204c47b936324620e641aec7171075056e90484ab241d040608085a10c3a208c24283eb07ca0fb41ea84ab093e211c908921f243a489c7a58365074e18cc1ae80ab0b761a5c91192032382056a423c10110831684b26415b896e174c58a410187d60f941f6810102b65934420415b82020fac1f6815b07ab5934910415b81560404411848507d60f94255815b2c9a0e4c908921f244e3d2c1d383d707aa488c90184ed07e6174c25b88470211056e1b28101904612141f583e507da16942e385c306be0404010802902b6486c913923d10b20f5c1ea83ff245e13b41f9920f246a02ac1cc84b72bb1056e41185a502020084014835f0b86172c1f583e507da056c420885529a6204442f88ab093e485c91b9231111e0f541cc958a91570d7c2e19213245a0f541ff83f3240a48a41cc88b6911f485c1ff920890ab2154898415b90461694080802100520d7c2e185c70b96121406183eb07ca116c035912d225e0f5c1ea83ff09da0fcc0ad406b81560d740118175056a534cab5806b10210406411835f0b86171c2e585b30b3e121401183e507da223c0809215242644b490c889fa4361a5c1158717056a543a080c017014e030c1eb83d509da04041f980f1071e056c44f922f246a48f490783990ba612dcaeb415ba26e44cc895913102b60e642e984b7108f211c44a489f856a534c40888171026224c47b9363021248b491492050e2e0e642e9883a911f127c23a83d7242d223615a938090b3486c991923890ab44d4991912c9097171c374484987464822420d22124224c8c90e482381860fac1f6836310462102423c86106f121061c9966b07d60fb47a594df074e48848979223243e480caa985bd0ba63ba491393c30e2e205c40988f726c620eeaf586d29047537c910921f2aa6125c91347f5853e0ac415a90948fe71fcc14e82af24011fce8668297214d1ef638094da8eff0ccc36187728267040c196813282a3148c0a846678f8e199a3bbcc7927511da625588cc8eb3554c0a5473f848a4ca2373c5a90b46185a370c57129211b6619f936a8daf1ffc306430583ce0c12352c6970156553a351c5bf2bf50d861d383608c9f1afc31c87688c27227c464457b866a4f721a8c7cb06a1157e3a793de8ab310dc63e427d867e501a0d0c59f0b521ba2018c329006102b605681a104f914e62dc818a8a1b401c107901c899b059c07f43dfa6060f7c97244c38986411c96883e52099130e97c905b07be4b82250c5a70b42184a237c5ab0b4a184a227c59f071d10362d385a10c21102e0c093c0879f525c0a343b98b7a0b4c8bd42b782820b0a0cac5d50bf9004e0098ed70f3a06540ee8356832b0ee47e382b71e960dcc33f87a90f3a106434683cf00263b5c2b981950b3e168478d857b1eb638ec7bb43cf8f3a004c76b8e4107733f1c15b8f4b06e619fc3d4879d08321a3473982c58146578215bcf8f00263b5c06bc5cb2c99004eaf98f4b06e616e42ac80130726035c1d7867f1f1d004e7a5855906e601dc0098fcf1eee0b142b685731f8e0adc2278f8e856f0b44af340d7858a11842fe88e111d6217c40d93350002009c753964f2c96)) (q (ReplayFast.packedGroup 6 0x60c0c08329066625c4029895a811b1f2ca888236803f03bca29401d811a007c16b801d0d7a1152046c01f0e02023424e87bd08561af44aa408d8a62007c046952d2d2a24fa046c7010a62007c0c1817f030254b4a2682550f361e840b183210d8a25d44b8835512da0234a88833f12b61ffc4bc46c58d8a007a3dec2d702fe0604a2689c48e03007400f853112e61b16b4a952c8d7b05fc0c0944c8a63007c0bf8181289a007c16b85310d7a12744aa842b13891af60bf81bd02fa5974723846e8a6300744e8827112a5127600e801f05ae14c424e89528a63007400f82d7088210b44e14293a25e450c1499076893b10a44a8440ba3424a1c0e1914c8637107c21c895085af0274335840a811b09bc046401d803e0604a96801d17fe05f416b401d8f3616240be8181003a0b5e1058915011900760be81812b1e00720cfc53122b503262268048818b2ffc48a4085867e05f40c08238803f060c0bf801f1ab2263200fce47018a02144c7818302fa06044cd801f131609ec01882e323de46fc893899d067e03248fa413188de0712064c21312f9007e4cd80c5003e02144c7818302fa05fc16f82f7131625a413d8031133a03244cc86d912fa061c24e81c721fd0326042898f133600c44ce827b12d2031400f81830cde17cc237849d23fa061c19f897c803f007c062c085131e262c1938329018a267200fc98b01922674361899b05f6262c064899d0d86266c00f895d0d7202144c7818302fa05fc16b9333131a0cf413d897d281a266431e91f5055644e2064c01f018b4f6c4ae401f863626743e08357003e0c6c4ce898b010a263c0c182ef05ee26344b4827b018a061c4be833f01fa1fd2062c18302fa03f4837401f803e266c18d899d13161b1435e8085131e24f40c1817d02fe060406180c5056a032415082ad225241b487f9127067e0bbc17b897d131a067c4b4401f830605f44c5801f056a0a8415682fb224d007e4c58121010a263c0c1801f02fa05fc09880df05f61ef44c6827b20de0aac8494131863626749a68997026214b44c84131863626749a6899702e21ae44c58085131e040c0c1817d02fe04c440087fd288a214417d87bd0e72263437f94d713262654434854905563b5a18dce4713361b0c4c5408583060604029895d0b5e16944c5808528620c6c4ce879706660d4c82d80fd0e021fce0c1817d0fe6457282dc98b0d860bec4cd408583060604029833512fa05f40c0808504151dce17d86e48ee31dcc3c48770a08f1edcb09502186824f7a80ecde11b7a10a471f49fb940227ec26b89fc9f97177c0ed940e97af50bc5eb4fc78baa16e40e185fe9f6b070ca904fb3856a217401380cc9f47110421a8a0e8a3b147429a85291c6d3e3e81b929f0252430271ac1710a5a10dc71a423797fe08da7bbc27b06051606294896289f31ecc2c044bf85de1f0419c835282af12fc0ab84f891530d1c3da865511513d7616f83569eb75a543434053866e014a7aad1c3053e47a27a1c32d286d310662088c8918b0c8c9ec40e785c2039a0b0c16101fd0ede1db88c48e030bec3714319920a00146fc42d78e020b5a029c111063100ae029802a900704d40b788029e8305d42de86232a0e064279ec2b1055e43c2798d1f3053e49fa797c0fd069d3c9e19e8666834f175c0d347e982e61fa2718c3371c613c6e3fa87f29e330ecc22b4f1781fa3b924e3c2ef01da271c16c4f158f820d5a77ac33f27b93bce1a094068e930cb43a44ed7a30644d414a91489d9b40848314ea78e8e211a751c42b12753a7669a87ff0cad39ce3e0833906a9390606586c9130138d603887e88edf0cb43b74e33813a1e1a718d33906a91ac6358847a9c5f0bd4a314e2da696356a712c0ef05be03fa708c7cb05de0d5a702d26f22e20a8c9524dfda8e6356cb0d467d8cfa24ea6d9ceeb2599368e865915b056a4afa6d0cda105621fca6d0cda121020a6c8374da185320acc89d4d89a2b2071c8814d87874e5172513c267144d1d6e3568480862b5a8c18a875a9afb0cf41204c7998f22fba6b9d187037e46ea6acc2ef2851322e55d87ff17492ade55c8ac700622ada63ecba500622efa423c52f02e2513a422c5e50dfe557a0e2c845038a211a424cc7d037e212263ed011039a3fc263cc9fd04d22de20f4c8a303d131de35486e897bf43c483d829f213d181e5c4827114890b2616486068e931ecc297874896fb471450d4aa594365844643487b9ab621ec5524b158b42566a552d37704ad2a8e9de85908b1b03c42c6473d8e7a1eec3744a8f867a0d3a546cd33086e2932541d1790e3245f2535d6592629284e785807e939f11043ff49c78f320d5a4dac0a30709260e9f580fe92bf356c9bb4927a65e284a46acb7d04d22802468c4dd099e2f8a005c20d001520ee41d84ae919b060401c8f308017091431281a5001607ba455c1450c99227e44f81c7039a444a44fd185037e46e22aec9270ab9223e028807890b341f414c913690ab21540e681bf235121568b281c7220d21260e39004908f211488081c7229521160e6919e9063452c38b914e904f090402d823890471e64afe473f89162f7a31ac1d1039645e22cec3a90d11163637f84c887f7107c1fd43fd82e60ff21ffc3af009109ce0e3867b044a1cfc413883104e50f561219328874b57a464f83d286bb) (q (ReplayFast.packedGroup 6 0x4fc49e386f90c7a36fc21484551d3516be03b850f0ada16bcb1c88530e524f1c6888f1d12920a740cc8edc8e53143c2d788532c7224044a2894b03321ca24a5c56f2c7215c41ba93530b4607b424149499e3a0a847eb49458ade01dc28785af10a61be4b16856d27e215cc2bb84d7128a05a46f482fb01fd250628b852f1bb9240603b856d0ade23c60428d1690a71e8c3ce877d03da355a394cf13053a3b4a2d7c56f0ae64e8c03b850f0f461e742b685710ac616bc39489411c923dfc4a4877d0f063d7c36d83231d8e252c6e78c5d1b72375c6ef8de11a22084c27887b50caa1bcc14e8eff12023c34429830b11e235aa4a5c9410ade15cc9d1894b0aee3dca4a5c56f0ae64e8c2b6966c929315bc2b993a300ee15b49e393f10df218f46df84292cd9250639480770ada15bc2b984ef1bb2375c6db8c5b085225046ee89458c7a11547cb49418a1e1e8c81080868e533eac39487a30f3a143c3c1877d1ebe3b3c81095cd127e0ce4b1f829d1e2124fe03b856d0ade5942394c0770ada15bc2b993c727e21be431e8dbf085211547c346f998b6145463145af80ee15bc2d785ab035e3eac03b850f0f461e743be8faf0ec212646e545af893a15bc2b993a300ee143c3d1856d1ede123c6e18dc50a2a40846e545ab89de123c6e1453386ea3acc741829f1d190dd61ba8f23053a3b8228cc429165a145c6ec449d80ee15bc24e85190a523a2228ccb290a222c921e9c0770ada15bc2b98db71b72145c59143ad9e323a6a03bc0770ade15cc1d683d080ef01dcb2f83d287b73d2c34343d387a60f9c1f08f6a87a73dfc1ed8f96875b16842d3856f0ae659249d183d3002a0d94b1d93cf0726146429983e707da397c73f8e671cd616ec1d68373002239ba299c50f1cf60fa47cb83ad0972030c25945198a1e059425881490a323eec7578fab1cf63d8c25b8129164d14661f383ed2c9a399a24ec56d0ade127459a8b2b0a322d0a24ec56d0ade50042998dc488df37dc593444d89ba508a224d3f92981107637c96f0883725fc15a897a87933fb415a90068637018cb5642378aea39120efc5c503bd058604b809b1ab902163948d110a3e34b200cc019128a0214132801c810b021400e816104d2006458089a482c300644a2408592da00660b093bb010a0064224865f0d161f2c042416196020212098c2b521250216042816112aa391c4ab8131063624fc2378236863704c40b089551c8e255c042818302fa0c6c02380fd1456253218dc1e30263058472385a50b5604c4b0a80470c2104c60be817f026224fa11bc18302fa17cc78b416182c200741348237135505867238053003a09a413089d3130e0cfc19a89d5006226ba042c053003a16bc2d28085063609a41308161130d0c6e029801d0b5e16944aa82631282058619f8e470dc5021672380190cbe014c2d785a50dc602143bc84490d0e34744eb40c5a8da03740b040858b5e16941e486e28033031404280190636031400c841b018a006420e89bb086611344d9441d8842109c22689b08837106c4dd842b1379106e210843713850c6e4e28421137d03164a8808512aa00644a7841d0836254c226894c810b006418d894f085a26ea00cc019018a12744a58961010a256400e8945046e252401889572a06099c49f4085810a25024b0c2630039127600e82690031031600c801d018a09a400e82631281031619a8052803300644b080c48033127400c49618032014c19e849d8f96347424e401980a600744aa801912c2098419e8986803300644e8895500a600741308987067e0cd44ea89a50ffe26ba00cc01d0032255472089d504ca4fd46d0897505f20bb44d789d3135600c44d24da180a6007419a8da09c8300644aa801d010a3686130898680332c0400c4d5985561832642d497029107fe033863303fd3026145933297ff45741509128978305cc63f408d8e8e0232064c54b0191077e0ef830094eb16fc15581cf2aae54dc0c54a698ba60e6c2fc88e111d2217c4588379083a138a533c0ab08d1275e2d585a50c2d06ee3ce879b02da4c9407680eb1e1606ea301c5430b11180635484a508fd163e301858f0c0126b61179360933b4dd477e4477888e11dc605499ba7561a1a4ccd6d92d8926564ca933c874b4ddc1d2911b29f5265e7fa9008932b087410f9068932756ccae2857893231b24293876c931f40340e190308b0305c42c043b78a3e0eda4c6c3231b41262e3a68c8492fb16e4ad1497994ea299a351c0250d451f4e3e587d28df7075453446d58df61b52080c3a3020107860f08e9892ef07847c8497383c23e324b8c1e11e1d25a60f08f0092bb0784764495b83c2399249ec1e11f2924560f08f68900307847c247fd83c23e623fac1e11e991fce0f08f888f7b090c00e943c8ccb0b8c332470182e250ca2f0cc090bc10dbe102836e8d8b08cc88f46bd8f6e53ca299c5332369014e9ec80528a63078479c40c9822647ea029cc2300a502360818e4080a7127404685af030605f42d28667046e11bc37180c912f225dc4b686c300a64ccc07e87f2819316942d786e3030605f42989333019203f44eb93e313a9032600e818302fa05fc99980fd1b422f0436187f5019226b2298c01d04ce269224ed38900390b5e1a7811301fa052a11bc18302fe3562064c19d2205006600c80c880a7) (ReplayFast.packedGroup 6 0x4c9da45158026502a27ac013125d13c6009939c8953004c34740af802602ba230c0130f5505b6009816c87a70f4c5ee425f8f5e097a1e8c1030e8e0e121b9c2f71de508dea7286f882ab00dc0ed941c80ef52ec6de8a7f08563782009cf4b0f3a004c3d3873502aa0dcc03b8f33046e55147cd423780ee3d2c3ce80130f4e1cd43d48f330d0a0dcc2b6857307a219e47eb8717203a08dc70043d180ee3d2c3ce80130f4e1cd43d48f330d0a0dccb27856d0ae638fc38b8f671fae38ec7c196492c5612dc7d740779e960dcc23087a91e661e74342964f002601dc2b78573150a3efc7ab8f9f1f763e2c1ac86970cf238ec7b996431f9e0f447818e6f0c3a086419d88ed2a69127668284d71a050fe626a8e0c87ef204c1bad3632b510a3e26e84d31a4d05ae69084d71a3d05564e0943502aa381c7a5828e82ab3d2c0aa87a90f3a05ac20c868d008e15b42b9932682d7004c2b68573008e58d422b816a82ab05540098fbf056a3b4a0aac1550f3a004c3d387350f5215b42b8857310b60ebca16847d02d73e6c15a8eca82ab004c1ba83f7138205ac0de815507f200dc39b43f7802612741fb8ee11e8e0abc7038eb287ef12a424e8ebf056a0fda254c49d05620acc7038e82893b50d44e043bf8166050c1df442987320e92009c0772aa6004a1fbce8f10a603f479243d391a22fc21dfc4ad01bd0e9625b81df2af654fa136c515157d077e25b881c83330094a8741878b7e0a7c81241698be217d456241658ff623d20aac1c706e504be26c8e0880ef01dc3ce83552a220cfc394407780ee15b40aa8d1102ca06642b78571025e4ee42b6807702aa375c62e857304da4e8c321821f03bd05962b78571025e4ee42b6807702aa375c62e850f0f461e742b9877d1bc64d8413693a30c861d847c184ef1f5d04be3ce87a30a1e05943be85630e5204bc0b487a90f3a4d4c2e2868682cb15c42878165030e0e94acc8d5703da05221d2c1990ada15bc03b81551bae31741d2826d84da0efcb2184f51dba086475c43bf8c8608ac0ef43a5830e06642b6856f00ee05546eb8c5d0ae64e8c32181df04520e942778f3b1e2204fc14e8e9e874b3cdc786813f053a3a5a136ce7b1ca239ac10984ef199d061e24e87290dbe4d4c2b6815500ee31742b7857304da061cb2193a3041509b60aa80770ada2cac24e8c5d0952355cae683a504da39421d2c1290b5d09b6b118e4c830f15b42b7807702aa375c62e812f03be061c5808bc683bf3b1c2778ece82d3037429941558a1e05940b4826d09e209b40aa81df025e01dc3d4816b0f3a15bc2b983d315a22af432c8ae5127e0e944cd825b030e066c76383f7077d09b6580812e82d304bc24e81690e5615bc03b826d08521ce403b850f0f461e742b785aa82ab01dc28787a30f3a15bc35e842904da055439c85abac7659ac763877d2c424d6476785ab1d051ce639c851118b6061c5e2473998ae061c5e1415582aa05a4395812e8d7b05540b4812f0d7a1cae02387a90f3a15b42b9897908a233ec79546bd82aa143c0b284f1a8da13c428cd5bf009113c609787a90f3a12e67a583af0d1911be5e68515178905a60b482df1de6524c2b143ad802a0122136cd0f0a2234320aac1df025e01dc24e872904da2cbc0aa8077160224fc1738abc82ab077c5938077025e1274394826d165e1bcc3db856f16522b44580893f157a061c0aa832306722c34b188b0705de507c75e41558e520f4c03b850f0f461e743c089e308560552136c7a709e1077e2b780770a2e316c090849d1bee250409787a709e22c0449f8ddb178a135c0c3941f1da504be03b87a70ade0eb4061826d02420f4c24e8729127e077c28c846f0a2e05c46ec8c5b065e13c40978ddb097217ac4298c36825f05c43d3856f09e2376c26b968b11924d7c09781031ad20ce479f41df8f3a15b43d38ddf09e237840ef83730be634745e341df8ada377c3d38c5d065e19542788de10f6a15c46e786f30ade375c4e082f705de077c5e38d4f030e58c475f83391ad5158e03b856d0ade10a46eb8de30a363712136c26d075a01dc28787a30ada15bc2b18dd701ba371428d90211bc5158e1d680770a1e1e8c2b780dd204210a621485270a223772214cdcb0a2a370a136c0770f3a2b44596826d1a3a2af21d6c0770a1e05942b7842902920f4c3c18519075a2cb43d187290f3a143c1e986550f7205543c0856f00ee2ca4237849d0ac61e9c35e8339161a0d1c3a584f10e562cba35ec07702e6278a278c2fb0e7105562b78077165211bc394849d0ac61ae436d8b2f09ae1bcc42986bd120653ac27881551f85214e3ce8f5c875b143c0b2842902921e0c237856f00ee1ca41d6849d0a2e04a442986db1bb6135c73748538a1e059421481490e521e8c3ce877c8f070eb428781650852052403b856d165604a46ef8e7b0f0619ec1b9478380ee143c0b28149127e15b462e81691df603fc0f18e51030e2f1a394c0770ada15bc37c8de31bae148c59546f992822cc428a8b28875b0a3c2878165085205241e980770ada15bc2b986f90a320eb237cc4291c9a01dc2b68c5d0b5f0894757442980ee143c3d1879d0ada16bc75784290efa1e0c7af8e830df2087c62e46f988521be42d7828f00ee15bc1e9851926b63a6a37cc7a30a1e4082214c5af1d5e01dc2b6856f0ae6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f04a25899483f308140cf81ad03fa07ec72384a10f0e001c105840d0d062dec00c821f03b205b40fc805f0401087e1ab80ff28fe03a407683d2800f06b40fe81fb1c8e1284102868316f6067c785800712ae0bbc7e586c504ad07660b381d904b507f6a7e864d0f0e081472386830f961a2c0d6819f03f6384410581fd101a11841d9951b0dce3204206821e8c9b06b410286830f961a2c1d981fb033e0814b4085da881b018cb3c43d3a98e53020fdc1ad03f60f4c0ed8d5a87a710343c383d3035a183c580951313a90f4ea4183d2881b081434181fb003206b40cf8f0b000e03ac40443d383f62c040d6878707a6081434181fb160206b40cf81db008e095c20686c487a7076c0238d5b13a90c466a78d4d1aa635045838ea314a907eea418e47035a081477d8b01033e1a0c0fd820b03fe011c20683d313aa320418884170dee17720fdcb0103f5172623884c68ae315c493843d3835a0814206934086df0c843a98756843f1bdc386420d8ea60c820d6c20d035a081410f8eec84c31a0c343420d841a081410fc6830811083672381ad040a08344cc82f71a3a1e643e083d3043e07549f3826106de4d4c17186c30b925afa10fc2f70742274ca7c41fd8c6207f2106c1ad03f7067c102801913320bdc68e87c107a60dbc36181fb05c609840768685000e06220fdc19f040a07ec1068f5f043e4734103914c843f087c88c41fb8c9a016c19b81fa8f0733246568ccb00623292395d3a928e507f618981fc8cb3196423f44f59ac2351c5158d0484c35b5c13043d3ab6209bc1318a3886df5ba4b504331a0b21c6482e426194b20984653422597ae0f4a01fc03f036506b61028683040a08940d6941f04b20254102808304150ae612b825900761b82135c03b037108961028683044a0bbc4e383570f325014126878300c602ec9e44225840a391c34189bf081206b4121801d0592507c11293db292e0dbc15c86c30e56156ca369553132908961028e470d06284c0d6840906960b24121801d033e53e41b781f9068a1f041ab86af267e03ec07e8717044a2654065877504d613d4b3d825b29820254060820108e2169c19841f986de391c10282c90d0626fc121801d033e0ce418581f906220ae42ad93c901d61b0c6ae80c112ea26524dfc015137d2a168a79127054241c2535c89908a91b8628a81b8835b2c040d645b18dc21c1c2d84a618a5e2bda0acc1591c691fee37a82e31bfd0e265ef87fb071245f252bc17317821e347964a2b806236a24ebca97148a2a5452b803114c108368e7820d25151d5e3ab85b0835b06b43c3c20526c11c26a7a8a6a8e0b40b438b90308663006c0748d750182118432c870c83771c2438285b0835b090c00e819f040a0bdc0f293f5035a06ac023833103764fd44ea820b048600740cf82051a3a1f04110834527fe1e046fe87868443090c00e81f9062208820ddd681037634724eac457264e3bc22adc6e50ab62652285c11b0a1518fe9c1863e866302741268457264e0cc2317c62f08c1274e390933e8c7f10dc54442258c7e3f64112907e93a31cbc3988460938b21bcae7455b8ab6271454a826f1c3527164e2826f2aee348a4e2cc2d1489156ea85855b155e09bc721455b8d8e542c69d826f14a1067e611855b033d270e02f809e938327044e192bd0e364aba4e1c7190e424aca06ad43f01a9270692592470e2e490a110c0eb02d9067e110872b033d26fe00b93c88437058c0a54209827a05b20cfc21b0412067a4dec38306d126ee4a290768443086c110421d855254f210dc21b043e081c8ea821d0e5640f24d9d24b056a42a2451c8a32549088ea53847c8413082411191249363075ca4249af81f61a124d5c0fb02d9269615a903e8027017c009499b859655ca4c1c2ad22b925fe342808292f7525c0b64385820a1d141c2497980665b7a4bac5c7094a31da4b0c961200e16d480249618b7216f483249598cf64bfa4abc019031303ac07f408b811606224aac11b0a11254ea4a87a292a30aa4156917c929f04ac3b38b02834f0afc0d3494d8c46569a4a5cdf90fe1252608f816c928b0aa41569170927f1d9c3b29306925f16fc013961e90c74ef44314901a69e131a447c025111d138eae384e2893b1274306406580ca01842d548d185620ad414f90bf061a4262451c2b521810f261e4906891370ad495947e393e610ac5da407b80a204a4011807b0fc60342429c74d023d127624e84e109b2349a406c7cb0ae11fee5ef82b5053a48d23d5c7ab05520a4484d47aba15e0a748f847a99fee452409490708f4f4484801821923011e8e4068c511892135c626474b8ada008208ac119022a0082211c423084e10f45e846bb8b2e1aec2fd413981ee1a143a58081027214ca3cec70f2a16137429393128f0703b40b64781a92e1bda3becf1b17fe41ca3adc30b12711d2e00c86851a7a020212fc53504bd1ce607780fe807f00fc01d816c8e6f172c2ec472b840a578a394c5c728bd1be6031816c8dbf1d1c19683cc863716f40c5401380260c6a357c0130d5d07a600981e88d7b004c3ad46ad8026260a347c0131d691a3600993ea8d0b004c451465980261ab2321c0131135176e0098cec8b8b004cb0745af80263d4a2d5c013273515ce0098eba8ae3004c2ed456f802652da2b6c01329cd158e009949a8a67) (ReplayFast.packedGroup 6 0x2a1e1948ab8872f0e5c543841f1511222e04b888a9a0754dc2c94cfb9dd64cc46c04ced8e2e164a63ec4df09a238aa4cec4ff1339315e51f84411a091ace35994b08d631d343584c41a72e3be22d8c0ef09921e642d84b7b810a34da28dcb490a362d0a097c12f176d1e7e3cb85888b631e7c3d285b0951b02ec144412f87f204ba451ca8d16f5214e42988a2951b31f4546485398ae45c415990768e9f04f40f44515836a14543a78852986b167c2d385a92cae067a429c1b5036600fc28a8015002e214a169c62305a5305650089ef05c627b255ec71b0e42419a391cde109b2373a06fd5b701bd1be63db960b0f6e1c8a368c6410da1017e02f86f885c330d4170860d05ca3052345c6830d152aa600b809f01752676201816c8ecb504c9458765250519ae3d98c4109f101be3358abd00de27d2360c0670d811f8e4ce8fa68847108c3f1431fa9620c7c9c9426d8a5e09b2548c68501010b4e2de82d303210a3e548828f1536134c5544cdb971e2e5455a893b1705133e5c38ba7157a2f343ff8bc6851f13742678a9e82d71834147816a99b3497c38b9262999f17d46464ca5994a47c23f1c7e31771132e0778f4f099606e2108c2111ea92c1e03883b888e711cc5834c3596ce2d4c1718b50973f2e7c1718bf08da72e2c30684d7171d0b8617382e1186905ae0b5860c8c87190c99046578cae13f2366c5c3284119ae03a807313b10976335809d04b9056e2ef815a8b271b4c2c986cc8e0b1c1481a4cc98562490265fd1c924da084c8a14ca5a4de0a7c8a144c5a7224d2c26284c70bce5aca4d9c9b32279327605d828a98fb10e421a8a4a98e71f6c2074c6f9fe2049c83545038a0612ca293c3ed206d086628e8527043131b6911829d22d931669588c59255d316e8fc829d2181316633c929c98af0ac462c48a39146454a1cbc43918d907f620f839683f707f40fd822b045a454a624c5bf263d082e7f9820a931b421487181c320ed0b36166830d02d91df64c6877c930f2afc8ac4965800e259209dc13b02d91a3e2cf94488107020454780828cdb0a2c336868e92cb00744b28267130d2e665cc8c7d17792bd66858cf112762bd2623c1bf234d18c63188382986f2d5c62885f3189d30b6003939e983b16e4a45933497ff0cfc12040bb817602dc0b64bdf8c1a17dc5c285f31a0d17de2fb93c495832b0480a8bc90be22f2a4a4c62b07ad18be19a89488c5718ac3174b2993da2e442208b8e885710ac59446078c0e348a215d38314fa10ac6dd447388e610dc21a89fe97af07440e5916c97a33f1c370c5b92bc917162e286e08f0f1e1c8a14bc397862dae5c889ed04d22daa5e1cbc304ca09c464e4bc3949a2ed61338a20964b001c59246318c6218b44e84b7b9a2629042208d1096db402c0359190968b36240e681bf23451cd63e2873490f74a7c827812721c11b0643d86c0966b38b4a534b31862e56941464b2f993e4ffc7194b2994f636e42168dde8d0f04443434b2798be3e8c62e46c1abd21b04ac44b25941e2d641388c5e961b3d2c39d430386062ec246ac0071802561c5ab416982d22d2c2fb8ac28c6b2c3446a43498c6a0d22591c26916d92c86590826704e228e2590caad04ca336a586cb0d04ce09c451b4b0d99b2099455548d591aa2fd2585c7db08292c1e5e489f508822f1a582c26504e232fa560cbb31b0617cc6c04abf957e0abc14b90a2957f47f414e90c8955f2d3c0119000952f1a0ca1646bb8b6e1aea2e0c5350b810236194808c93231ecc4c8402b86b200aa008c39900210f3e02983ce952b08cc45549418a5a2502515d52d2981215e29b88569353001caa645dd80324fea13bc00704ed09d6003827489fb05c44d443ab87561772240c4fd093e16841eb801b0b461202509c019004127563da94f68d4b124435240118b6e0042332c3270cc9081e1038c1c8c9f1ed4327477f8f5e1dfa1dcc22b077120ae1ad882a8afb0ca42be49d3865a4d1a42bc32d10ad26ee15782b12175266603e8188932b017c03185aa931f32641328a44928b06b4a94491ba2a60734950480d8476080c404c23b061609023c3c1cd24d51d5e2e3964c825f04bc70b47538ba620ea36bc6d715e91c365cf8bf3171e2fc40188baa8daf1b5c58f4389ab5e0e22373c7af0d861c9227ac4f51b551b5e5858b2100622c12362cb2f1bd21ffc6b746bd9b622c7c36b8d648d0f018c10143f989b613841fc456d8ada1af2326d601003d16c62d88460861f0c3c347444d8f6e1b1c48d844c8a2314443268c4d09be3222326c4db09ba3142283c507227a440c0e491588a0f141c0e781c12345172681a83ed2509156e28a81b48a23311c63984e118dd14361ad8f408a0f46540e1924689d7046c28343d38a560f4a250c11b09d50f4e29b8ac0843f35ec10f8d8281e303c42e44227931e3fda10fc4d71afd08662888b44842f0f748244215842608ac80d420fa3b6084c8b6420b9b22143410a8227224907f6829916f044e4a8a0fdcffd045240da0fcd1dd041e4a8a0ecd11d042e454a057c0eb004202bc07f41bba00a086489141ad9376251415590e6833f06eca1d4007840a067c0d681fd03f6391c2508787000e082c206868316f600640fc821f03b205b402f80990402357419c855a843f001c3c3933f03fa07ec1028e47059206b41d083570e36)) (q (ReplayFast.packedGroup 6 0x5cc55887b71a5a2b3428a819d0bde2b5426b941901cd17be5668acb010e17bc2369519159e0a1c13d8b6c9a63276c3b8827115611dc65808d1d15b61f043b88ade8b071f0468e87b71a5a276c0b9858306964dac09bc8c710a2232ca228acb06722b3c1918d2d160250347088ab105be2b3443494d70dea54ac56a8ad7026e066c0ce874d15a62b242a4846d2cf61422481c7b70646276c0b98d2d0a56160c46588c9122e242c56586c327fa1e343a28b0115ae2ac41738f2d0dce240c56985eb15aa03bca8e8d428ee314ac3d98d2d13b605cc2c188c9121618ec6a383231a621dc46b78adc9a8f19bc6a34d6f8d862b2a6a3cc23069534c633787c71a3a0d2a696c43713b5340e68187b92cc5340e5f787b517e1333e31281f09923340c4974c7d9b0e52525dbc461059e1aba1fcc47f281202e407f412f825e2edc1fc8c7c9913009499a4c43887a286a5dfc01700912ece5d98ba5157627cc42b8bbe98771d842c995c526f130e69b29478986f1edc61b443b9856306c6308c63006230ea217c42f0876310a4d2cfe1134a3fe261bc7b919192a2e8719305056a45b2227c44f06c923468a888d12531123e54592f48877313c21a8c4c885f10bc21d4431891e351a217c42f0862321a58fd171260e08ac82a443b98ba10ec62f42758cf609d2530cc1918a630a40188c38932b1e34392473d8e7a1cea0b4c16915762c7c2f98b1c8837542caf78c248657106c91f9189053a43f2192c32b064a324455847ab990e17c46444317862e226a3bdc2af2a790cbe1978b508a5b1dec4ca852c8ef7345c5308d1085ab0b5416c85e729090a4e3d58292842b085461b877b199d2afea809287039a45324c3cd51006235b242ccabf10b2261a64ed281216e04a48184c819dca07440e68a848bc7178c6c94707ac3656d438393ec8adf15bc64e46cb8b6e1b2a57dc5b90b6e16d48c4452d960614b469b452195f61482633d6571893168c1b247a7a2fe4c6c14f923684233b3410887a6901b2024adc880c842b2d9c3bd8b568377404c10a81ba986b4f4489b4215842a404a5fdc18f1ef631222a0c1290a811b2e38b86ca80c705b405d8062933b267420b481f903e07340e3910e8bc745fc0e091b6852f0a5c89785e322a5148657e8d2d0a4234425b7cbad16de09a44f84bd781f62a424e2cf4f13892dee0d48d5a96932874003965319192d0e7fe9055056a3f92598d16118e12c660038b50865f2d545b48b5300622d9a192c32f064a2ae2552caa50c1902160428b7a8f0f2f5c3c34983a29e0734944415982b21562478d485186a54ca40fd17f037e46da399c7332895021647880850a2634c21e9c3d313062b1a11bc81f046e2cac5a4851f16852a9652584d7148d2656295853715f9260e2968bf2828326546ae40df8282037a4a0d2b3254e124486242a7839245b2151cd6f13060a9c1519182910316e45fd85fe8c1f183c39d400b838e002a40fc94111010c7e9bb831e80c7018c598430f8f2e0c3a316c62d19011d7e0c1881e8e131ebc3af43858a460e12187c7a1061d113626e844c8a370b7c38442199632086428d46518ca2194c407442d954a5bb450c842d18cd3626a4f86349a1f001c6098a1f04d2323a648c32716a921ee687887a964f001c6488c20937726ec5934d6985ee501a195cab516a20cac5c14c8184a232024ddc9bb1f4610dc50d49bb943210e464349b3acae4d14076856e9307455c15592b8854b26cc6b482a5130641ca152c2a7054a42024d9c9b31376453c15990709aeb53a4664c045004131566648e05054e0aac8a94bb198961832543ca8717620c9c5634c4b989635d462a4cc99c0a33248a14d758e361c849824d6fa66e49126b5c455072e25126b4c2a905460aac8664cd999b2496a68fd28524f21c5c940489b81760a12304c89b1e7a182483d48819102347a62bc08100b2015c2544afb95f6594244dd0c51136455257dc5130a5a2bea21fc43f18ae341a247c48f0932123486e4d61806e01226abd29d25421c5c9524d53883e36f453f842d1bc9030600d80c108ea0f5a545d3010e2e4bf201dd34b1c6600ea04dc4131b1e026a20fc41f08721084701441f9556107c5454d4f8916125c9554d4d9a9a008c0138ffc9a9b41dc0128fe480f70f8c03d4cfb9dd633ea687cd0f1f1d351e24792ed09224382247d0e725e6123c9804d41aba616a4aed49c3947e341c1348c948e97004c4e1874a887f10fc526843d1a6510fe21f843b1495349e0fa82a08def1bdc342949701010a6e14d957290ff1bd443f4b7f8ad653c2590cb2116fe2fdc1348a029a4327bc4f8803114050a6e64f829b2c06167cb3241fd83fa2a4c2108dee9a3f378c2908e369a1f04ac0968fe498b75adc6ef495f92be562214bcc5b055e0a5c84d4d0d80e2199255bcab71589322e5df8c8b17711ef655a8b8f172a3a9c5c142a18f7a095214cc29921824a9415091f89a0b09c46824cfb99f64cac21c843514d9325e5208d1304d2325a591cb23174134165758265158518fe138826519a517765628071140110ae64f95e91c6506dea3993912ae5026e208840f013606da14dcc9f2c0617749d9825485330a6484d82b3244d0a6614c829b21cd0e5e215863f072d09663de8258950f0ccc5434a89a2b2455438b915c8bc70a6483b403b9b1e06cc2f1803b082d) (ReplayFast.packedGroup 6 0x25ac22f82d30d7e203c1dd863707dd0ea65c3803d16222e3c07980dd072643b468c849f075110f609e85da87530b4406e8b8713da10cc01e8575072625b486f84b308b2114432f83a9177e361c1b280fb0b42222c4ce43a99e960ea21d9c69b08be1c9c7128b8a85a70484168848501a21fc40558b87007a27b40798173172a0d0c34f82d28687224c234874505a719aca64863b06464dac5c842d187260d8a079c52b0a2614945ca8b8d171203241a18b18807b00f4168860c807b0b4c21e83b30f860e4c5c48ec309a254c4a438b8b01e635e400f85e10c0a00f42b6443d87260ecc5c48ec309a21f149a89487171635e400f85e108a6101c2b643b3aa2e2e3c26a83ab97160ba66c3801e85a70e4c2a987bb171e3b0c26a86db17163d2ca6542d189be13845c48b11171d092e17d860d05de2e0437a82df13da10f40b996b90bee1b6458c41238d2e048a124d3f32d2617120d2c2af253905f624a812b01a1013615f82e8803b3d2c91e801d244e2b24026817d2276009481380270df5013602691931e9648f42ea817d2276070c00e922700f3001c37084ae803b01348c9817d227606fc91f85bd003a486c03c88e126b6040491e920f246a066e33d83992b5101e600e921b033605f489d804d232606fc9aa8efd0202483a00ec19b003a05f489d923f0b7a01348c981bf000e0924813935b247a175433d824b1022204c9b8935526c623f477e81a50bfa471c90780290726016c161844f119a537c9a78078849748fc12583e1247205f489d85bd009a464c0df800710ce429c13ac3af02f1092e0cd817d227648fc2de804d232606fc003824b266a00049ad923d09f64efc0d2424b8492409c0cd801d247e01348c9817d227606fc0038811102a4dc49aa93bd11fa3bf427d91c7241e48f402d82c30756580420393a0849348fc311817d227616f40269193037e001c035917b0772204440a867b26e64ef491e83b3274d066e0be913b247e16f40269193037e001c0cd902700d645ec40c88150fca4ef4124921b129a223a124c17d227648fc0269193037e066c813917b1022217c12291c72aca4ddc90783f31f4e092c566419b809a464c12291c70486066c90d86c1046607fa0cdd23f26b648f433d804d23261754124817d227616f40df800702ea3c8478f835b0c46066c40888151026203c9de936309f619142fe85fb07c21d043d783930dde48e446e88db06c605e446c8923090a429c055877b0ed9066e0be913b247e16f40269193037e001c43386fa809b2b4491e8acf247e01340be913b15a248f40e685b9000e066c9078275244e028caf395ab204e009c16888eb214e486c40d80fd2a8e062c09f933284eb05f489d8ad1247a00dc0e685b9075e01240eb91f704ea0b4c813874b15610b4e13a817d2276001c01b83af0092075c8fb817f06ca0d8c09c85a1214e2b5401382a905a6486a13ac17d22762b4491e80070336483c0e6806b204e04e4853827304970e6491a419b8496489c1d19603080e01042f4838f02fe361c0eb93a905361e040cd806b0586409a0cdc17f1b0e075c1259227074601042f4838f2c06101c9d487810536066c90d862302fa44ec568923d039a001cabf83b926665424813424b8336486c0be913b15a248f40e68007291e0f7447688f5074e1f720cdc041009a05fc08092270146409c02e95492a8e0e9c227934f06c601e623880d8809b2b4491e923f0cf600dc307819b02fa44ec7908f1f0092075c8fb804d204e04e485382a9281a2932026c67b039a16e40038025271e01ac3f08ab10772206440a871f0e26187c31087e510661e5403c8275105e01341254ad580ba55248e5954708ea03ac06c47dda6e6206cb01964107e60022307c7dd15aa2b4491e83af03ae489c91a91f70c1e19fc3908aaa8fbb2b540be913b15a248f40e683af0fba27fa56acad115a70ebc3444ad1938e3f2a37dc139214d0f560ed8d6084e716e41fb886682fb05f49b0923f045e471c3128235204e01ac771923d04e626a48c988ed0df64dc41ea417d82fa0d3a567c67b247d1f7633f92268e971c8491a417d82fa3b8c91e417d83ba1f740229235247e05f43a591932bbe167c4e38ce88e97361c90785d30cf616d4567802f038e56a4470937110be4d54005837d03be3bf48e383f3245e090c3a547dd83ba361c91a8acf241e001c91f87dd23263b8c91e85b5038e19ec5ab95a9177623849b8935500164e2c9b58387066a2eca567d20f07322b367a5923c95974e1c0684ac9873648d2558d17b0772204c2ca95a0941f001c99d48478e8e0cb442347779b3a363c3bb49db911651a2481c24d0471036606c9584906303ac10447719806317c1348a0e8cc315a42b38dcc8bdf0094ab38c888bc7364c72c85e28b0720c4390871b230d0ff607b868c875342cc87890ef0e7656721a5c86f2a32334215cc3af0fd506761d49472826f1c1cae740f3888a1bfc6bc80f318ed039e09b948301ce2b6209bc34b29fa5bda073ce4715ba039c56840d58d3202a406a40e79a622b6c3e580e715be240c1aa40e79a622b6c3e589db0ee234b42c1850f0a4a144c5698ad70e9a0674073866127b20ae409b833927fe0ff428284d708da2b520cec5830a262b5c2928ad31a622b6c4ed81730f6e34b4a5082ef15aa501c26b81370b09039e5648acb13b6))) (q (q (ReplayFast.packedGroup 6 0x13d227dc4a728a113465cc8b84899301bc0738b4713d10e3626484c70bca0e321fbc0a7015611fc97741a5a1be06948b441a388d601220cdca6f197209945dd4193952e3bb2004cf4b001243ec0cd8fef0326068c22981dd21aa144c0cd8fef0326068c004845908a6077486a836321fa4d3487883f708de12dc875849f1c7111be6cd8d7b0c76367a1fbd5cf093e548a0eec0190072113c20380ef0ded068e873819321fa077486d83dd21f619e400481a283bb43ec0cd8fef032643f41b283630b4243c48e5867900120e6c6c083e721ee152caa3419383363fbc87d8193210216e41c981dd074e0ebc10290d521ce43c487e82c521b6551c1fb909108de0f9cac790f689832a7421b8e28895f52fcb0c8b9306d111be31281cd20310fde2e9820526ee0fcc0e684af2bce0de6470885f26cd0b1633c83f507ba523c1bc88ee8347068c6c0419ba1f6066c873800921fa19e4162419b8326420487d85b921fa08ac1fb917b102220544099373277a4d8c26090d521fa43ec0c990810b72066c87843f7875e064c84090fb037a070c6b0908a84130f8c852400989a211bc104819321023d2c87d8009006e422c0e1803921aa174c01485b90cde43f427d8fef004a0ee411580e10c4a188c12183f689f71344adf800889a311bc1028209032642047a590fb001200dc845803921aa00a433790fd0a26070c2dc819511c223ac472885f10364ef445b8c892762191c1f98fef2afa436a237c04500133d2c569800921aa01240de8f4b21f6064c84085b90cde11bc7f7938f09a2204a237c46f21fa0d8c27d86250c46424486d82c304660324af444fb801243547a5804921fa06f410490fb032642042dc866f135223bc268d3630a2656a2237c00900923d2ca8e80070d06098430587c912a643c21fbd09103fe436a004c0091e961672004cd87000e0fdc0c990811e9643ec10490fd0d1211bc080845121b60fcc27d88ed11ea4dcc40d80092c810fde7a590fb0326073484042099e9643ec0c990810b7219bc1b290fd04123fbc26883e507da439c86d90f70202120486a90eb21e212dc1cc8525009206f41fb917a8a4b3d2c87d85d3032642042dc8029006e0dfc845885f038623840ca420986ca168487e83630a4a00cc01a956d0412158c87b452586ca16842cf90fd06c63d2c87d8193210216e43378049037a1554aaf90d50ba6158c87b849f21e243ac1cc84b72b522384475885f10360dfc00085248ac700641f083e721b6439c02e954726ba472c20180eb027603222aad0fd0aaa43dc25983e108da472c86d4555893e547a292d641104a08144bf964501f60a92221c05d003220c4aa341b7848606da1bcc5d310c24d8c44483790bf2135c22140b18b7219e41f580b1077107762aa81bd0a4a238442f8f4b21f60e9c86a85d3075e439c1c98193210220ec03c8fef26ce0fd40ee45559e9643ec1d790e70326420400381cd0d0619fca168b648a4b3d2c87d83a721aa174c1d790e70726064c25790808a3f0bbca9941dd94ca436a0d1c39b21e1064e0cb81dd032617640d14513873243c20eed41f0a26068c1c980071e9643ec0ee81d521761cec9fa8d1d0f561e643e093e70a3e356c68785250aaa17c45a44555991a286c619872102e61fec6104525800e19fc621451f988a115c87345139602507a0d1c1a3283e011c0d18683000e3d2c2898409189d144e7a590fb0cf643f20d1c197034606f40ea908b21fa3d2c87d85d50b6a19ec2fe88e126e24d54005909104623fbc26880d721cd13461f590fc834743f40d18fef032e3d2c87d867b0b6a172c0de81d521160654475883504ee028cb2690e683473d2c87d867b0b6a172c003823121225704476937126aa002c0d1908a89830e8c08093a721b512f6148801c88e30f9496a446f8f923d6a16cd029025242ba135c16705b209aa234cb2313dd117e5c58271148d10ce023841d89621faa1f7c765249649143b0924887772714a0d43b3803235d21d5c0190296053c02c810d19910ea6255884a86e30dc45f9851f178d0dc6289846e807b00f45c243438032158a169c40f0c5a1042168cc6f2205092e01281c317a1055e152860c807b0e4c01e8b8f01e72c441b1403d970e27b4219803d02e603cc168857f01ba232c45382d302ae2e541a1824b0e710d0e06e8b8b083a2e04076824b01fd055e1c98b87007a27b421982d101ba05cc079857f1196229c16983430c1a231c459837117161bcc0ab8b8d0226176a1b8c393170e00f44f6843305a203740b980f30afe232c45382d306861ecc48b8739000e2d441b8839d9b0e3d3a1b8c2df0c1a2e04b09838717bd0d0e7178b81083a0eaa169c12105a212141d480d127ca24343f88b8713da00f40b980f301ba0e4c22d80ab073a0b4c3068d791716117c1b88b9506861b3c2d9836486e31b6c2aa84b285a700f45c389ed086603cc16883a9073a02ac090848501a21fc444981730afe232c48b80dd0f6e0b4c233869707650b4e01e8b8713da03cc1b882d2873b116c090848501a21fc444989ed02e62e349c68a6701923bdc34f832329922e521b8c43302e612f42bf88cb10d60e72169d3db02420b4424283a901a21fc44498371271a0b4a1b8cb95170e27b4219803d02e603cc2bf88cb114e1bcc260837105a20ea4090848501a21fc4464887912de) (ReplayFast.packedGroup 6 0x362c2799011113a0afc01b81b9103606f418d41f1812241441f3962520bd07be2d285a320a20f9c82f804b016607acb2b8143063e222c4d94091809602447f5935920ce01640f7829f05560ac48119031207607c425684a7040e168cb26420781660c3c52d850906ba12a20f8c10126b2419c14f9023138a02cc1b480df03d6506c2d18c4106ba26ca0f7c101208641640f6935920ce537c2de8485095a129c82f90570ec21a5c3078905121e224c40d8467000a06420f6c4b5096e415c253939928110246a6f804b0202410c20c85bd1cea39dc24280590eae419c15a885d1022205c40a937110be23dc9de818f20ae127c82f90590ec2238c2c985990b2e1a54349871b0e2a1914818867311be221404881f103d902461da83f328ea52349bb809103de406a0f8c029005e0ffc0eb901083db0df426c8380831f11c482c4059830a53fa025c1f1030a0134a7c804b07ca013410b818f03e2016413a8fea81bf0a7c15890232076050c0f54059a0b2016415c906680b32174238838f20ad013602583dd009a4bdc02583dd031e554c026930503e2061402c84ad093e438c977802708e221743e88205041e22ac950405980960f740c79553009a4c140f883632732037c8718497004e061454583690b3e0e4c1d392c500b24bbc0f684b51e9e0a349508145152a55b400391db040e20e4acf91ac851b4c143e887631022205c42f88f7103a164c8d68ce9189507b61fb847f2b6e07b409082051f65016625b8490809b063c0f885bd009a554ca6f83af0272121424f8009261a02ac02c928901f61a145489593027a4af42ed81bd0ef50166154953d037a07046b091ba809b0ddc0c781f10632537cb2683af093e168c2b78497056a16f428688111032205c9b893e5109a1464068800f014e02a4090922d0586020404391e100b2015c1d68205199e26ac0de82ff24e60134146458d8102209c043456f83e211c4003885c8a1b009c42e87d1040a59149544491892e0ad42de80ab0d2e11c4233885d11261904482860e8633063c18c83a306ca167c1b183bd826e557a18cc1f10b7a063c1bb860b02ea012c311835b21a2537c1d78485093e43a434b84b70632204440b880f11ee175c8438d6103ae42dc155871b0d9d0c6634b85bd077a43243e88319123d0ef6ac9805900ae0eb400389ab037a42dc155818a86ef063c1bb860b21dd0dde0c780072aa64c5c1bb930b071f127ca6f437783e2012c3028491077a1a5c05582b5004e05d41ad885d0a1a20442e688930f9e119c01484b506ee4b2c1d1838e831f012c1f0930f00960f841f2905f0272012c1f083dd25fa537c02583e107ba4bf40c787572635063e24286b90966012c1f090f30b1a07c415a86b9004e0f9482f83dd25fa16f417592370d6a15bc0c78819102e4f9447b80d10b26048438d8bd71a3d15be0de83ff006a00cc2b7956c8a330ad401380d32a7a4e140de8817110e14622c6c1f1056a012c1f283e120be0f7497e864110ba20649f280d10242217440b884d056a0614b2683af05860204ab6859f0092479c02c8057037a20e44d58243250230f4026c71b009907c60f8804b07c20f7497e80d722fd0bae05486992c6507c602583dd03e2085c8b683dd0b965164871918d25de02acb3592f7090a558c1c99553260a0e9c96284b71f6e241438185fd254107c602583e503e2035ca6f849f095a1214aa9907d230e45e48b9964d075e02ac34b859f026e557c8af84b708ce2274449884f120a1c0c8ac959300b2015c1d689ab037a452c2c182ad05d504de1d7849f2b9e077409b41fd8b1a57720f8c0d72009012e0fe92d503e217dc025904907da4b8c0fe92d50456187c15cc4ab0571187e96f904924be4b9c155871b29be121424f81990d2e4b6a307c4891b3117de025904907da4b8c0fe92d501fa537c06b90d92aa6127c8b292e72ba24b6a025c04b02724362025c1fd25aa537c061804b0bee183c8b295630b964fa41d5460f83fa4b54a6f804b0242001c307875725cd183e24282b5159621722fbc1212aa6127c0a292e725be4b6c94b87630bee1f54ab19164809707f496a804b03e3035c8b2404b83fa4b54a6f848501020b0cb2683af010e012c8eb85c7075a081431292e7037a217496f8911056a022c4088819102e4b6c054937127ca23dc24f921903e2034497182ff0a6e55442c982f30e36497a0fec419042e0f9c971860b03fa4362305c4ad01bd07f620c821703fa4b7a302c2b50b761a5c2488117113a224c40d89050da221720fec3dd07ce4b8caa992e703fa4594ab1918d25b617dc94b85fd846a59122fbc0ab0d2e125c38189051126119c25b83a7258107f61ee83e725c607f4102821304525914af191d083fb009c1ee83e725c6554c97382b5092e16ec0c8881927ca11c496d849f06c64e640fe812101a107f600c84192b6e11fc4ed868903f911c640c8027056a1cfa10bc47107d6085a238c47120a116763df859c81b303a406c455f8672157a2f2c5c70c8517860de8d048b8b1b6ca3c459d8e9a30ba2bfc65f08a115b606e818888130bf439d4261873209ca049d40d26d61f2c5808f4b0d1203ec1d783ff177e0eb4019856d01262264add862f04c1024e04984088adb3d2ca6f86888ac7275c4c782650f05155638684d7173a2f940188ba88a4b0cd4268451395ea)) (q (ReplayFast.packedGroup 6 0x24c694402f800e4444488885d004e0ad48d8881927ca034c05481ff231d004e0de810f286a189c08680fd038a051c6b984971b0e001c00991111222217401382b5236220649f280d30152463c4e2893907764ee41af811d0bb5004e087943501f6004c093802e827700cc09d41278026043c07d897f002606fc0868147021e50d46b981bd01fa071407d8233168a0acc09383ff152200cc1874127837a043ca1a8627021a03f40e281471ae6125c6c381652cba229434483951a0e0d7c303402f92fe08e419e8a90802706fc0879435037a2124017801304761a0c12b80931dd9004e086810f01fa0714a1a88490046168c2d08627028e35cc24b8013024e396a017c10d021e06f407e81c50046361ca1a8165005e06fc0bb889f0b66189c0a38d73092e0d64772913701520bac06987610fe2207c44987cf1b1601448b9848110a9049e17f830b1869004e08780131092043407e81c5000e2d1412081270402510407341c5837a065c3c5419b81262f0a0c9c1bd033609c451341478b8e051c1b24169a64e115cb2e4165988e457a0a3c10f028e58a41d7965d037a01146c380190126391c9e68769103e05a419e938b02c905a60038193037610b20b2c5c705761b8c3538955046d051e0879629075e59742e380fd021a4f649ee80931c8e339442c88a2821f06f4087410d837a0434087c1970389043608681c7039a3c1433d9112821b06f40e3810f039a3c147f88d87220a07440b28147000e05a41d79109021a064c11c889f051a441c19e954683271a0c12b8192821b3c140e681c7021e3fc407d897f1e0a07340e38169075e44240de8019021e3fc44d78045004203f48358d87220a07440b28147000e08cc44f8689168a0a348839547021a12bc4518759056644520b4c1bd038e043c0e68f051fe226bc6c381d102ca051c5df8169037a071c08781cd1e0a3fc4024803301fa41ac07d8a912bc6549409d830f222a0acc5a2422d9c8e18320b4c01900420a840228093033505960de81970c4d043e0e381cd03a206f46c3810f028e071c0e681bd032e44320a3c399220a50d48cb410f82ca01a40e381cd037a051c087819705a1051e0b28f2e821f05941a781bd00d20594087941f047a004c0a383b3012608b42f081f302d108b64f285f31c8e279a0b4c27115fe2c3c9c582ef1c8e2d3458480311695051eaef85a10092176c049835505f600cc3cd816904b61a1a087c00704821a0c073814729d20f3c08793c9008a024c46a4165838e07340e881bd1b0e3c14880889f0c4e441407e867b0b6a0e642e9906b02ca445424b87170bf223a447388b111ee4fdcaba910b21fe07fe177886e82cb3c140de889f0c4e071c0e68d87220a074488080fd20d605941f69553103d05962e380230cf6001c116870f0ed20aec0ff910f221616640948495015626a40b280ce845b174c1cc85b50bf223a447288b1277a16443ae89752216122c9fb41ff8b8e008c3b482bb221e442c0948495015612dc4a580ce838708b49ea41bba94e07fc169400b892217ac86581c3075e5934a6f85a10b8e002400590bd218a0e6438b81bb093e430c00884b71b060f2c6bd41bb8012432c863876103760fb41f08fe1217e08c6aa380c92395002e0e190cb046219ec0054231820242fc1d7964d0b3e557ca6f90cb07ca0f847f08137218d002e0e1964d0b8e0024a6f83af0b3e557c86287170bd6361c20481bd2196002c83985bd15623f8409b90c70f0a3c1a0e1d0cb218219e4862839b038600e46c383a7089e06f41b28363096a171c24280090e2e163c58984e883874304862839b219619e400590730b7a42f42e98231295617e40de81c30e2e420c00480370b8e554c2658369218e161c25283e70aee430c25b8dce8463174c1ac839b219619e400590730b7a238447293bd0462423410984a906760a341f390bf218e554c06f91a5001108c6470885f001641cc0e685d30736002c83990cb16363f84af1820500f20a3427993668017124400580d72181002e39b856f2106071c865867b0b6a065447088eb26e24d5441a800b211a4d841188fe1014609da2b7c1d5032d14369b89355001513ce1f99377217d12a610995c089233d2c86444218b062a0c8a3404d809a46121fbc04302290e96413808104810e3e2bf845886ef1c64004435d902e23dc091412d825a039a18fcdcf153610846fa43199116104215dc4a50bd904b615d90cb1fda04b487a430f870e2f0ca409510858b56b406742c38ec20f9c6f342bd89ae467215dc2bb0256049c83042bba07a04a495b42b98b7630ea146c5b5058909d694887172529085e96c930707ca4152107c5771bc507e60fc916e840f0af415d82df295d07c63c4899483df26fc02441ed8ba6063c60e88e1000259f20ddcd851872360a0c7c5d3073217fa048c47129a501660c7905700b240149ab80912cd61214ab1839328b2554c7f5906720b202ac34b8197074e410c25b8467112a21840ef81d52021024602c80912009063e02c9005231a024682f83e701ae414202cc04b012241441f3905f00b2415c06fc48111210166048905107ce417c02c955320cd016602c8feb030a012c30284ed2bd206ec0c7885c80b341640f8904301224d6482883e720be12b40bc9459009612040f7902320ae167c1c9906701be016424481ed074a) (q (ReplayFast.packedGroup 6 0x1d841f684f3118622fc40d88f329a656cc75b95e90a66167428e44819d8a3dd474a84f30902534a2a3c4a706c5112e09f84ff07860ebc095844b1eda581c44e8897103622f42798f7502f2558c74a94d31d89112e27f83c3075e15a42b281010ac60d8c22595cf1b9e0fb42a58f5902563ec49ad85468a9715a42b2854b0ab9112e080844b29c61e64301444b8b3a0ebcab184ff078601a4095856b0ad2112c9bb8db51bf6190411d8c648a8f138c7e0444baac615a422585470ade29dc550863b153915be2b4856f1baa37046e887610a8609c47d08ed50c5245ea2b7c071168218ec59f45478a8e1e7c77c45638ad6159c2b485650ac619847108df30896388c54c863b00e2389c9ed8b3a8ac70404ae7455d967a01c454d45339b9611b46ea451d8a3a371209fc13f078514762b385690aca373c2368dd68a17127c1b14503824213ea27fc3af10d90f0e1e18fb8899f01442b5856707c61a4426743c3875e04ac27f83c31ec2138c9ad8fcc89c715a42b283990e2e138c30a44ff8256125c2498ead02f23f121e1c1011efa0ebc095964d0b86172c7e68edb271e20449b988930786581c1f18fa906c6127c7e244f387da3ac2274c5690aca1392267c5670aca0f8ca5444af90321246460853c8903206c461412b9faa04ac76f80d70ff9084e2da8013275d04ae0958e7d0ffa3d2c7e882131f0204047b2938f1022217c2408614842704ac73e813f87ca0262095c7fd0426537c09c800902563d1409f8f8109223f24254c3e1013112463fe821329be04e41d7800902563d14b26859f26b63f4409b95931f7a557c1d68f65037a19ec130413f94ca04fcaa3412b804e12142de85670aca0abc0c888111032224c46091d31f5a127c7e48767025614f2109c2050426578c784413f8ffa4d6c7e881011eca081411a813f1dbe002433d81cd04e612061cc8fbc88ff04f4299874e88bf11ec23f85472b6d113e0228d3d03110596399877902c911263b08493030d10ee0058d4f12810f3e38c959712f90e561388a508623438c981916d0b7a033601380cd032103ce0798311075e161a188c55129be4f32187c019008625ea184c019080e00e44bd42ed82de0e12169ce4701260b4a175c2df151d0b4e6638a2d000e09c46038b7705a64e2c17b8c23198a332c64c8a8f066a2b9c4e78cac85a7001c9fa93dd2906301c177833516ee0cfc2b142d18f623422166c29d13990a9e2de946f26690a867a5803703c90a364128bfa82632a14098800904ef0a7400e4131853e04c20e0c1c12331089e13b822683830a340e081cf23590a361539108839307240e081cf237109de13b81c1039e40420e4d1850392444a13bd00503923fc210cc2191c321474709852f1c1d095e29781711a6a4db4099423d82de1992100c2ab001107fe336801b155107460038c01141a09a462741c5abca17ea0b2c5710eea1cca093c8c926be231c4288127026502660b282f7013105a602f80ae813305945808098828f006c693409982ca34743e08c232906391c0a394a3000e0264a4f833718c2317c4dd8c5d1856318c60d80e72a0a1bd41718d350cf65094373409982ca34743e08e47028e528c003843b02ca34743e094831c8e2a3c04c8de128721b143064099951e059468e87c10f5a520c0a394a30132344c6718d17114634446798af70dea15944238d350ce61ada04cc16902ca051c68e9343151e1f043cd87972906528c00c825b04ae356c4af809903ce0e5c22a83112792157428582e3046e49a20b4c14702ca05a468e93432906528c00c81ab008e33ec22c81c51aba0d8a0e2c9452a960a4a0b4cd1d0f36308c11781d504ad05960a381650e1e024c0b48201164a2a3ca4f827d06ae1e6411e94ed03fe074417380310d860714a1d80ed280a065c13b85a32cae03fa13bd42119ca260a11ec473099d08069fa816982d2024c0b2814705de2c94a4f938b038a07440ff803129d907fe54082711bcd07466898271148107166a8827114a905a60b28147000e2d649c582ef293e2f345cd8ba700622e1a0b2ce47179629fc13880931bc9051e049814702ca29f45828bc902d2379c64b81d11bbe07146bb8b2c83a3540c9fa93dd1bca0bb419a8986838b07147238de4838b14bc3d9833302de1b0c61183351ada1d1c08189b50ffd05a69c5814682cb051c0b281692716330a0b4c165145209c45b98147192e05a46bb8ae482d305a46558177866a308a0b4c9cf197a540c9fa8cc105da00c46514165828e09a413389f502ca278c0b48335067e297c64b8a8102ee0be41768a7f006229520bbd3f514f61ffc0238cfa82d309a41338c2313e905966bb8147800e1dc2093d4550611043e00981bd1ac104361d7964d29be0eb42ed85a10b8e0f5c27f8502813f1a241cb40618c920e5a017c0191331004e0098369037a043ca1a810d028e03f40308ee50336356c0e28627002635cc24b802f02ca127c0879435012638e41cb8169075e5972030c10d037a043c07e8147038a50d431380131ae6125c01781651b0e00644e2812705662d1435a893910de02fc1dd93b90892296c166849f28d614cc030888b013d05960df8d73092e06f46c3816522e602ac34b84b708ce225443085d903bd049e0de810f1b0e271408680fd038a50d40a38d730c4e125c01781bf02ca07fc8b984b708be) (ReplayFast.packedGroup 6 0x391c1978131071b11a431a8b2100622dba074c9bf01fe03a4375438ba83e35aa197c4cd113504c61ab879b1c8e4fd41a78093099a04c4771832f035b00dc009413182623204a6e8d8705ce06b420a9464865f3b8c117893300250b86098800705c1098e13183570f820d3c1918e4727ea2a3c19b800716c62da45b3832f16aa03b43a38bc129262d72131c3570f821e6c72393f5069e006450089fd140627b41c58d2113e203b43ff89d9151e27a413189eb23361ab21c5c335066e27a4a1389d887032fe45d182e317290326064894886cf14ac5f3413baada00d409d430f87961aa4b6843078ada0202140c033082d087e10f872309aa13846e94203816e3392096c0070482053c0964117804e24bc40c93e51022224c15a8307022e148c9ca420185520802056c291015a0c6a0ffc01b0502080a05bc7790d560ce43ba81ff176e0a2c05b965b01fd07fe2e386ab06720c3c0c187db27f21de40ff41df83be3f9a187c6ab0b8e1de40c1942b09720d9216cc2d924d103e607c868c801b0034384429b801a22d211ac00d2a5d086e00687d883c30034405415f801a057a0eec00d11bd070e00688da813f106404f41458436505c187406f80de01c40734055871a0e2a006c0550b8e003205ac72b0535003600680b4827f024c30c400d827e003402a81c30b8e0d940d78393094a05120e1c13f00aa171c0ee81c307262c5ca2f8800827f003402a813f03c23a442e381dd87460d92006c00d0387549402a400d80aa00341d787291001003602a800d0b8e02d6b2687f2801b003424281c2801b01542e3964d00aa171c006889510c20d947a583930c2a25da006c0b50ad6159c2b491d308ca118c00685970702219445784e9073204e40f0935b1d51070e0d78054831b01c404c40b580aa171c2ec80b482570f8c04c40b5825602d20a2cb171ea102d609f81e1028a063405a89730b0e04a42b281c316550636aa98054828b1fcc0f080b500aa159c2b2814512e62c5c40080df12ea245449e854d0aa60f946eb41458242078405a84951e9625dc0c688bb028a070e1f6893c831b015442f88930c2a474c3fa83611001061e1f68098828b01542b385650a7614fc243875d12ea200209fd35900a904ae3ab8054816b01542e3964d12b5015602a94df016a051473c8055025612140c38e69093e39b4738813f1cc2040472e84e31e9639da0c3c0b5028a061c725812b1cf2159c0c68e4f0c0a02620c6c1c32ac5061e05a81451cf20154095818d1cd21a5c0c38485095a581c7368e7111261d8448286cb26b639da0e1c3af00a906362538187a9be01520a2c05509fe0154a6f813900aa04ac2b38565028a127c0c68ea11f723ec409f87611ee2035c5329547030e3b420c6c12b028a127c0c684e30e2e04e40ee81c31d21077602a83a306ca07743eb41c380aa04ac2b385651eb23d8406b8761027e3b047a482b52a8e164c09084911219063609c805526b604ac2b385651f9a3aa47e08761027e3de406b8a652a8e3b640c3c205024212bc42e4145827212cc02a935b025605147d28f9d09c60ebcb268f510b3e0ef20a2c13900aa4d6c0959607112a22b41d780d72c9a16cc0c681451d52061c76c418d9d423b440c3c0ab0a3105162b485650e2e139a09fc3e106cd0356aa3844301e6100c22840558256015406a813f03c1035624b87f280ab035405a895b127a04ac0c388012c0e227444b8893103621cc482818d095a07843818531152a05144b48055122a5184102823510ba25720c6d607112a21841b483630b860e4c4bb86150385061e06a856b0ace15a42b280df093e22441b185a5030e37b47078e0908f2276a0c3c0d5016a256c44885c312ee127c095856b0ad2061c6f584450c961fca0c3c49f27320d8c23b845e827f02d409c895a81ab25cc06a893d025602d44ad813f03c206341b483630b86061a0e1c3a70fe906362b3818d0b3e16842e185cb06be25dc4ae82b503860f8430289151002472c23687f309c6557c3fa41c38ec23ac4460890d19da1fca0c6c3651e96061e4bb83a70fe6138c3fa413f816a256c4b980d5127a04ac3b085670aca1fcc09f84a710023aacb0383e1112e245445e805d0a7a0484040413f86d2170c4bb84e327961fd206ac12b09261fca05ac13f025624f40c38801016a25cc06a81e1094e0f0cb35895c81ab0f0c4ae876107da159424c8541117e23ccad9896901aa0acc9b0822f0a61035624c84cf122a1d841f685650a8222fc47995b312d2019c31988c1121a04a401185bb11c603542cc8971031a070c10295f90a610f0e3f981871002124c27988c3117e230440d88f3121a1a8cad984490a6225a43ad8970816b04fc095893d0fe6061c400856b0ad2159406f849f122a188c1f295d510ea4dcc45788ed07862574a088393038614c405a81e1092e139205ac0b51f250f0e2b595d510ee206c3f383e5030e2004012822b29a6556c28181e0830f061c4b987f3078612b40f0809112ba558c1c98b1687871fcc2449607112a22b42b4856506c60e4c272418787da3aaa09fc44b09fe0f0c1d7812b2ac6142c2a3813f1d023a943b084f3118622fc460881b11e6243435195b3030e002c743875b1d1504fe09583c309fe04fc1d795630896142c2a384810a3a3ec40808f5909c63d2c7e0451d89fe0f0c09585690aca))))) (q (q (q (ReplayFast.packedGroup 6 0x11043fd8b530d860034177834f04c60c8c1e680e6801b001c052806f16aa00fc3378c2d00762d8c4f4844102e60b243c6800d1ce62da46ff950505be098c073400d8f221e3c3c68007014a01bc5aa803f13d200ec5b194771196245c463866f0592283c00680f19ce62da2037c03f000e02944f4803b16c619bc16487b500de03c43a38b6927b6039c08180f98ab20262078c0f100de0d1c01f8007014a27a401d8b6328ee231c428866f185a11040b982c90f6a3bb40e186730cea195437c89d516b60a541828c9e81e301bc01f8007014a27a401d8b6328ee231c428866f185a11041648eed0d061e3437986f516be2d4ca3380f10206042c0738b6127b62da42be94a116b901be17f803f0cde30b40528007064a0ca403740f1814a001c01f866f05921bd45a9878d0dda27a401d8b6328ee232448588cb122e231c61681730f6a03c49ed8b690d860ca43b5821b141e0b7c39640f185fe231c0b9832505de086a052c03b000e00fc1388a190cde0b242f98eed12ca1a0c50382e7014a287c361814d01ce03c4396891d1226233c42180f914120bbc0ad40f9800e1bd40188a0b26920cdc7188111069e09e4a3f82c701f2054c0a5850f09f103c6003803f04e200ec50c866f05923bb434184d709ba03c20a6c007007e09c40528a1f140e19bc16482e7007628642f98eed0d0623ec22684d701e305340da8a14814b001c01f8271140e19bc16482e7007628642f98eed0d064f6c3e08e7301ce0d5c22682ef029a1abc05284d701e22852052c03f0cde0b242f9803b000e09c450c82e727b6039c226814d1ce6282c3e0835705de282413d93d91ca648cc50b8165131501be9ed8b68807700ec01f806f04e24fd416f93dd0f9a19bc00382c90be60bbc3248c0b0b12281c50484191422143c04c86f50caa259c50f83390a8a282c4548a16807700fc037827127ba4fd43e6866f000e186410a8013059228341778a090076284421280a512622852052c6f509b20e7a037c007014a2da401f8b670f6a4f7419180f313d22d4407386c3031a56ec5b0809900de0bb20c6c007014a2da45b393f516a203cc07393dd06460b7c01f8b5d019614d440284c9026902960038b6727ba4fd49ed833901ce02645aa8b5105de4d344f4806f16a608f41c6403f800e00fc0498b64807f06cc17781a103660d347238007007e024c6468c2105ce0cdc0738339191e30cc37a8a1b02de071c30c8215189e004c373803b123a31a43f7808f084e063405241c7800e00fc04981b31c8e06840e396e3066e039c50d816f069a323419c8c8f0f5e308436183230c92302c2c4841918d2143c04c808f00e20e14641860318e2032c40141c7800e00fc0498e470342286c7768c8d18420b9c19b80e70672323c191868311f6295c26b8c7101e231ea0d9ce47000e00fc0498c8d03423084173833701ce0ce4647868327ea321c47d84d709ba31ec63881b51dd906867238007007e024c64694cd18660b9434181a1191e06cc71880e706aa071c776879726960c740b1825a838f001c9ee8c8706aa30843cc88fb292a135c63d41b384f2001c04981a1191e391c64694cd18660b949ee8c8706aa308443787990d864fb463d94a526f638f20d0ce73007f024c003803f01ce4f6c7238c8d187e323c0d08c2100620bbc61941a1800e30fc01f80e727b6323c7238c8d184200c461980190d063bb40add19b07fa518a01fc0931c8e1a0c0038eed059230fc0ad8c87034210b40d9803f09ba135c6388c7b036b0e7407841b3800e286c4c489851c8e0b2416f82e706ae49443e08c8e81e303bc6c3892501e228aa0d0cd87165d056e0038a1b02de30fc09093f527ba0bbc616834518664d3404c8d0d071900fe0038a1b02de26244c28e470592321c21687b70b0a232ca228917007e0d5c3e08c8f11f6195a01fce470592001c1778c2d1866411c0e3952a807700fc9a5803b165d00fe01f93db0a2900ee01d833902b6327c01fc1b5007e0c542ad415b8c6610341898572829b001c5984143a5fe1d8c98040d381de0bec30d864d0781015e02b838b1262503c2d485e70b3e3f2c180873d01d2034c0b5834880af03f402b814306ae1f042b0414381fa050c1a74057806e012407e80f70032056c4bd86ad089e525c4788057066e05320adc0fd01ee00dc0f5815b05aa06ca0adc1eb006e03f400c8243074658bc05784c502c60934129809d138e391c1ab834f02b6503c3cb87c10b3e169c2e681a106421424180834504320f6410283bd26264c2496e91e326221a5c2dd882a877b08940b58ed7039a1e9a1d1c1eb01ee00dc02f8095138e24ca1c6c093000e1f049c58d1d07e10e2e0768bd8865f1c5c01382b5125e55e440b859711ee5822137c48d2c6d04c659a81b281a7391c30683570f821e643d6834f0646024c9fa896b12de27b45c88b29172a2e3c0b98263156a09bc2978d3516a2231c46488cf066a21449af890b17061ef40998f43068e1d1c9db863900da31fc3b682790d3202a4069943b0fe21ce4328887f03b903a61ab87c10f36391c1a7809328c603a4a25868f281e004c09882e19dda0cd41c64131899a096a074d4631c8e0d3c04993f5026203a419a82e10616327c1c540e986ae1e6c09894631c8e0cbc07482e1a83e0b82197d463065d04c6a31834f01263bb419a83570f82) (ReplayFast.packedGroup 6 0x1e943cd87a10192054cb4a804882a7005401989791292110c0a940c980ee061ca92810b06ca170c2e5879b0f4a129c0ab9695009226bc5eb80c912f1042e0c3941500ee0d942d0820f00a6042c9a780390272068a107c231081d061eab1807706ca171c2e18689030e12b424f800b279a083c951929d206e4a948a980912535083e1208007085d061e1b285c70b861a243c2818704b2161c1074259a55a4adc81c92b507d60e6c777420f841e0f9c1f4903c841f098c10792bb04b24ac2131d2bd256609661cd85771afd083e1618761041e31620c3d2a3253e061c81b42538b7a2ac20ddc04300c906ceaa981b280ef094c09c8363288e09641b485c70e7627042e583a7075e098c102820b03f606ec03b8a4f1aa509d620f8de484c70d8ca23825906d2171c39d89c10b960ebc493868904823232129d66b04b2511c0d7815683d34a740f492a122a64a3492082530552009cb0242599c8e0d8c1d793cd035e0d8c02380fd286a0e9c1d7944704b2355c13186891145098e544800b0efa182415a89c5077609d411292bd255610ec2f984b70126382a12cc60d0efa182442989c507760a3c21d8e17086e3722129d2a122a6073c920415793821cec0ab423d85fa361a10dc2fd177d08661ae892e842f00e4140421582c213320f4d2410e424a820eac6ab016e1ba20e3c047032d071627683c6836b03f43c341b3a6b221ea032c0651ab9068617b800c80e701c403980e6831b51f46d6409782fe00dc1ff81d503b6013409c83a1075e151c1b1841d0e76000c0a0823b27ea1164a8f87a28007000c7a5964d0d12026404b80032c9a0da493394bf24fa0fac1ee902d2a8e496a04bc0032c9a499c67d83970032000c1b483a7031a06cc2088319012e0684adb41b38032551c02e856c834300642b6418da05a06349334191a6a24c9a0c6c11124f9062670a84371b8d036623c80d882f72f7c30c92f682cb0904006403f856a080401f4055880e01520adc3eb00b1054e2828ef92a8d05364bf816d120607a20a2c371178a0d9c5f6413b8cbe4eb209bc2850d660a22095c2af05620022094c02704520abcab7410b86ca167caaf40b1a2f6522405840f1855612f206bc6171602184206ac5bb0b261b3c3b0869725d903163b0929e817706149839055260a5bd433d8099042e0fb498080df25e641540128185163e4c14b20881326c620649f28689260e16f497d80c506c605e4242800901aa02ec4a2817a81ab4c145dd81950b1e46bc0eb8c4a818b0e4c1d395a9259102ee983867b20aa45ec4088007004a4bec1cc92c91b0e075c8d7850d0baa477c03784d9017603f400440bba0aa4c1c8bd8811112620642de8007004a0b3400e80bb2602127c97980ab08ce550c2cc92a507720c2c4af821681771f949f2812907da0b1203dc05f04b101be0e685b90389019e2de822b0bdd01360268757007d01361d7803b0d720134033807b2ac604041d0806f0131019e35c806680f71ae402683af0076537c24f95632c9a000c1d085b3013201ec01382b50322204440a847126e64ef48159275274e496203dd14d22820f947fb406fac9a0ebc00194df093e16cc7a5956300de451489f914b00224532037c3af004e0ad40c8810f102611c49b1924f24e61c5c0c74067809a00fcb2680030b4a537c062818929be12141d7956307423d2c01d83ad037a01bc08080670476039c3d48c9d01760cbc1cc925280df0e8401d806f056a02ec941903300f6498205dc03b056a009c7bd8819102e204c9f288f726c6034464e87172c12164c33d86ba80df45247fb812b228101361d7803f00764d6c06b836506c61694026873b00060264183805d00de183415a914922820f848a6404da6b6035c1d783650b3e0d8c01f80d5026e127c001955f0e7600ec04c806f0c1a0ad40269145229a004489f406f8e2e012ca7a403f807600fc942928b00de492c3c283ef26b6035c944914f054a07344a78145172901be945803f250a12a493194df2c9a02642d085a50b924d748e5805d02765524201811b01d602eca5e403f875e00ecab1914f004e3d2c94485b92516537cb268003090a127c93b80ab021e00fc81a80d501e2498c09b92550ef612dc1cc924b1af62a547db91cf10221fda01fd64d0006558c8a792890b7208ac8bd8811102a217c9b993bd00de4e9c01f406fa5120e6425b85d306fe00a41ff81bd0cf609ca01fd2630202495201dc06f029a00ec68c8008807742e4037803b215e3d2ca6f803f216e127c0858fde80df01bc7ef90b5030e42e2037d0b500de42b425490b880df00ec857806f1082472a037c03b215e0404855935b216e42d40a69525001242e43b0810b0a0242cc39d83990e2e36c42cd859d00dd053601d83af215d00ee7a590b7083242e404c83dd07ce42b485a80df2aa642c400490b30e7600ea088c3eb0131042e85886b921720ebc07890ab0d7217ac859873b0022560a078d64d0b3e537c1d7955f026e12ca01fd0b72c9a171c004803f21650296023800c80df116467d90ae807f02641f283eb07da42b485790b501be04048588011215500ee2f58717215e0e6c33c801121561a241d38dac801b391c01f866f0d06001c01d8eed059202945b1800d09ae13745af81b516b90036052800700de2d5407880a5000e27a401d8b6302e600fc33782c9185a)) (q (ReplayFast.packedGroup 6 0x102a03cc1cd00f105860c08630828306040a04153a0ee073c871407582fe16a40dc85ad0d56067a039c073143a01d44f34151943a0b8c504408d801a05845fc815317e203cc0498a01158a2fd40b787b10c1a0ccc0a88bdd011a15ec5d741518f62054c5f880f3158a28040b787cd0c062f2c5f5863b0bba05420b0c1531dea2fc20a9c09302a605846c48b6682c3024cb614153975e2f2c2ba80931402054c56281031a061564193860c82a700341c386350c1a0e1c5fa815327b62fe4a4f8baf0e8e0ca450081731796055e29589f682a7280421b8bca829f1ecc67341498d1e56d2098ce850c9102f69fa80bc825b07e40ec82291a71049e2df85bd260d047e19a834e823b18ec168411b87ba026208cc0792b560fd41bc41159b5e29cc1348cba8183001c5a440bd8126116205cc0f1194901862cf85a90dfa1cf2000c0bd00c203041d8873b017204741d3811b0ba60ebc6a6839300021c3c09681190b6a19e425286a90bf2238442f837f096a0fe2060c0611e96030205ccf4b01720184060d5250e7502e6030802700760094000870f07260e9c1d88fe30e763fac2e981cf0b7217fc470885f06fe12dc3948fe680c300043878f4b00c202e41c983af074e353405e80c1023200947f38feb1fc63fb44b084b702290466000811d023e04b408d84b70b6a045633c85d305820dfa060c0bd00c202e41d383cb075e353408a8f4b0e1e009c011811d023e04b408d8961096e122c33c8a691ba102f65a78027155d02e605e80b9022a114a05ec0b906c6593436e80190436222c05c8061022a3d2c17a84850966593422c859f0b461cd42a7844519d22a3442281190236047408f812d155e0e6425b846e8173018408a8d4d06c606447a580b90956589c17e93ac817354942594061847a007c7a5812702624d9403087c708c1018609387990172196405e8d4d05ea04c443781151e961c3c10d839300c24f34451406186d216cc6a68ee71dca0cac2e986790bf2238442f936707e6018205ec3af043502e608a849f01720ebca8a84588173127c4388d4d029e049c09882f510de04547a5800100320e5c1f9840f1be202f423a80b9043605241c980c1114657a411b861d1dce3b9419582111d9a54d42e9886306f9053e7a5812702624d940a7849f0b89053e17a8f4b024e04c472a86fd19d21bfc36a811508f6537c6a6837b1e96004c17c84728263274439784a512ea0d843a6830f0d61049e7a587292c4d04567a581270cb6045400c96270b8e26f2096d007004641fa093c7c307b5047e83c80231ffd047683e80232009046e7fd802320e904660138025169e3f6c7f38fdd1fd610a47f141159e961bf43e1865d05ba118206dc335067e1b5a03dc0191aba036c03d410d8f5e5a7c3b6410b8e8e24b47a1409f824e13f2032c41b18e9014e21f817a801701dc08a84ab0962002c0a785c7021650d47a581650482001c0de80e7025a0d94b26809903660e9c1f3810c801704542e383650016299403b8115095612940328f4b00a60ebcadf80870d12249c27594bf000e31a46438c5f25a6320a005c077022a12c4005810b286a01947a5820502320ebc1d383a5124e52fc04f4119aa4a045204fc09f253a454c950928d1236098208ac10b01fa042ca1a80651e9601dc2428119075e1a244938115072e52fc1d2800716f904669ee810b286a01947a58077090a027c22881158016249c8a992a52542214c6ab8027000e01bc2cb950e82173d2c085873b0b8e593403b80651e96042c39d84ab10e204541cb88232c190456085807700ca3d2c39d84a5022a0e9c3834115a53a01dc7a5810b0e7612c400592a1094a4a6c951870f090a04549468e570732174c9fb8b130425043695b92b522ae4a7c9478b1b2071042e03b810d075e042c25684b100ca3d2c4e081390d12249c13a92a304ea3794293929e821b558c03b810b095a12c43c280651e9627042538053021a005401c8037054224042838bd517f22f8c5de836d252a4a4c3b0928e821b3d2c03b810b0962270425684a700921e1402980dd008606ec6ae814109e21834275823f0416128c151410b82160e9c048810c82173d2c08c9563021504660058f4b00ee0e4c1d781c703d2055c255858700ca0d441cb4115a51a4a8494e839903d104367a5810baa4a055a048c1c72ac50196048804700ca01dc048835f0601019604883af074e529c1d8839300a601940058047008a042c9e98411082a1e6c33191eb0c9212844d581e90a0e11ca085c05300ee024410a888b02ce058c022804700ca0ebc1d394a70762042c00989b1013604c42d382cb0181042e04883b1075e249c3448077074e011c333805306be03245fa8be1279a2fbc23984d7253903264168d9680cb01dc04883a7075e014c02280db00ca0c62048c07700a60244ab18f4b06ca16842d185c70192036c0b085ab01fa1cec4e0860d1812046408e811507ae085a064c3650b8e3d2cab1815701f6032423583ac81930d942e38f4b2ac6055c07d85a101220324029810b042e068a085c403021a0f5c4d5804302350246064964d0cbe032420084050f361e9403b85a30b8e172c2e1969500920eb400b838f292a16242a8860311a6120c256956d0bb6002c08f809115822f7c6d189a507ca2342048d2af257640ec8ac92a901224af2064c1870216) (q (ReplayFast.packedGroup 6 0x27a067c06321c5032600c809d02d2097205cc73b189602e4306408fa2660a548be4083a4da450c65f822b00b640a2039ce47011e003470d8d2300e62cdc9c58e1d0192527c0418d710ffe00c470a94e11aa90326047801f15260994169408f804a023c9c58e1c811f020c0398b37152627244e594831846385419a806f1ae1017e02f823a810751ec0c48a9280e7001c0298c7080df001c74e4063a2da4c14977811725f9015606e84fa80a3104c0288c730bd2266c1b740518506083201fc18d14e100e610a8b0a803f015401f8bdb13fe05bc723808d003e2eb401c8bef0a522484464935f0b022e4200fc0391c8e023401f8bdb17221b1c065801f17c2134c4ff816f02422fbc6818529124201a446582e311422e8424d84bf08b611743aa8be8803f00e44ff816f007e2f6c5f78529003e2fdc5c8805105d2023468189210d8e232c464891726be1f044b18bad067212fc1a98ba105be59a2028cbef007e2f6c26d84dd1776034c046401f97222fbc3d9803f17b614a407789ff02de0ccc028808d1af2007c22d836b00c6136c5dd861b17a611f404788831a6a1e3c464890b1321018e27e86130b81014601f8bdb0d92032c199852913fe05bc52b892118fe137417188cb11921d0c0ae8ba1107e4d7c3858207160e04d201fc05117ee015401f8333172100fe01f8bef00a22fdc02a87b300c627fa02ac00d00a62b0a028c0c90cce4f6c561803f1a062e44028805513fe2fbc031c15917910156193855f175901469ed8ac3007e340c4ff8bef0a922f245f48105118a156201fc0f3158600e600693dd0f9a27fc0b78323067e0cd45fb8b91175a391c046803117420bbc076858901fe143c061810a806b35840e0403381ba07aa017c08d0aaa1b4a014c67b004b001c08e4021883236cc09d8422803b3d2c98f931900520e649678d8705ee00a498f801d0be24c641cc92cf07364c1c08092e91b0e102401c8019029646240109069271e20449b9814503ca0674b0180ef07e6101c012817902d24c7410491ec804b4624004803f0c1900760109069263e4c640148399259e0e6c983810125d201446c384090072052c8c4938f10224dcc0128007028a00740d181e500de0674b01859501de0fcc18483c500e608ec1b1814101fd007698c8399259e00e46c3839b260e00640a59189004241a40128007028a075c07e80fb05e646f400485d500de137c7da801d10de01544d583f7113500a60109069028a00a4983868918d6028c5374029a63e051401485d50ba646f49678d8703ae02f2014c14b23120084834931f039a00940038145183a1c3c0d181a104820bdc9c582ef0a4900860a28021075a020c0a59189028a00846b091bd037e012401980350052361c967800701fa002443682cd003a00bc7a58136805f009c0df85d7000e03844338243048a20448f69355034e018a010c019000e052c8c48145037a010c01780fd01f6078c0048685026e009c43380211032029c9f2886d019e0484548402f8086052c8c48145251600bc1ea840903460534278875f01e21832017c13902962c049459189099a0804017868304b62c9a017ce47029646249458201263213340a2814d02c608cc02d802f0101058e8de91ed04aa091464a93f509c2326a0a6c2010c19052eab18145828a071c8c441458762052c94580fd0012009c1c9931f074e0ebc9678145260d052e16f804707624c7c0e7813c828b174c03c413d83461cec04641378b7a423a02cc05920c904760d0811d27ea321a08ec1a1023a039c9ed8c8f0f6615d40068c21008e04dc06e8a1b189e10bc39c81732a1a31ec46388512a060d3c68e8c8d06460cdc3cc87fb0de630fc6198235138e587413c8c0f048e5c5208eca1b001a391c17b834f186e0c8c08e4137801a391c64684e1008e313a08ec15918bd02e665280b92d11044e0b780710239036606c93db0a1e38e406c850f028a044c06e814b067a003206cc0d92d820f4a06cd38b0019032619f800c8113023423e8c4a80fb037462b406989ae53aca1282bc80a72a3c17b8197151e0bdc01e80dd067a01f49b580f307560ecc2878069027a03ec022816d0112014c04e8355072e11540a687ad2aa6214c7a5801313da1fa45c7405381ba0cf401e83ab2aa604dc06e833d007a01f41d98a8f01f60eac23f82f705de54cc00c80450042029c9b58f27040a03cc06c816300a611cca1c86090efa21bc1af800b1e960e9c064816b00121c5c158907c82d750e415782b322c6461c8ba85f3096e130462d416381ba0484429860d16d63d2c18891ab131a2bec38b80cd22e1036606c82d3151e0bdc19e82ef2a664daca23801313f209a45ed40d9826e037419e803d00fa2a3c1d582f705de54cc00c804500424dac79380f3090a058ca2393db074e155c06c89c5002611cc5b582250349036606e80f30efa03644518b6b02d646aa0b1d3db0ee504de1d7803c80a70cf49b588a2807b2a3c19e936b1e4e037407982f705de345422c8cfb026e0764029803d093a24c40094137977e0cf409b81630bb5076614c9457052d037606e80fd151d0726a6c940481bb037400641b38926122497640dd81ba011c1b141a3a9ea146c001419f8e3245c20c8c0f11e61019e1f28066822f123408b41878f961a2a0bfc5c70575058e0b1831682f703f447841658392) (ReplayFast.packedGroup 6 0x403c814838302c2410402084bb07221cc4397862b00a100a68298ffd20a216e42e3814d1fca03b40148153090a12ac252904b0156022c14e901f04061c3c05b8867102a204c9de936302b102de05b82050286405a0acc5b901da035a0a9c5c7029a3f9482681d5203e02a414e808b09161254825904f0d522cca014d053005241420a6d35920aa01dc076806120a616ec81b904d01223ff40fd82b10316205c47b860f00aa412a0a4c0ab0152029c825901f06c22712045c0ed000e022a053c0a701561804825414383023f4c1858017016632141a24141818602446a641378e8e097a08ac6531269042e023803c81f316fc10c40db8b7e04da01fc2fb007d034e63690e2813f203411d81f72b7900fe01f83b1013b3cd401fd5530e7500f6049809d007e003404f89f304d22dc406980db011a53843da800d04d22dc4a4f803d170a2ee45d28abb02060c9c07c40dba93e3c9c1788b8527ea09f46d98c8a81a7391c01f800d013e02744f9826916e2527c9c584d0813f00fc006809d1c8e064c138809f293e4e2c08a409f85de0274138803f001a064ca4f8a5d27ea09f45478a6d14e6278404f81e70cfa1d2204fca8f13c209f453993f514da527c52e8c9f264e1ffc51f409d800e26dc537811d137200fc5dd8e470326527c6b1809d193e4e2c6d7809f27ea2a3c6d3932700de2c7204fcdad1a0e00c41778d48813b001c08e809d271636ba04eca6f000e047401f8bbb0326527c6b181e7007a2c7442b8098807f2c040698d1d0f82308c7238007007e0744628809d16f6327c1108a60807f034c68e87c10f5a308c191948305ee391c00c8a8f066a05040858b7b2686327c06d81e7045e045404f803f1b5e36c46a58d670882050c7bb409f887e144a01fc11502e2006401f8d631aca34fc22081430ff500fe29780190ffe027c0a1803e822b294c5388a3f14ba00c4539410b9c8e04544e18149029a1ffc0b8852f007e042c361803101860f44051838b14a505066d38a6d09ea09a45bd8cb681a734743e0948305ee308c723932702822a3c19a80d3022a270c0a4814d0ffe369c5368269196d05364f08b1d04d22b8a0a4cd6314ba09a465440d3a64e0bdc54787c1066a034c3d68019037a090ca51934301b613d40b881430b0a232c463944510fa05245398daf1a9636346858d671cc60b8ca958869104105260b881491a92338469f89cf14a505262c288c70dea1fec67f8d0716fe33c20a1c4dd297235146af8d01006236520a0d483264e115c68e87c10f320bdc723800703a230646268a0d18a63144a9d94a302e630a417187fb24de05244a9412d89da46cc1368517158d03162f885f5011902b603080fd280d01de03b8061025a4d6405680c5254904b69519359015901de03e806101da12b40a0966b22de4be403b814d025a050c09c9052829b01dc8b792f9056e414c0fd814382864d6498341438b72322440993630e2e063c1d392c68283018403b8091027217ac014407780ee55a49814077895a4d6403b8f4b0ec64c1203ec06101da01f2014c689048200a203ec41d01fa01f479a811f81220502080c90712124d8c9de80d7800e19ecaa040b9856249ea056c93f028501f605681d3034201f412040ad883a053420e956318aa02e4306406181da051403080ad083a03f400192fb06c6121425684a725ea4bac34b80b901ae4be42bc890f10364dbc97d92f90b7645a415580070315035e03092fb25d61a5c001904d000e035c8b482ab0331035e4d6810081731c3c06b40ad81fa03b40a283b10726018497b8003006e02441d3916925860d642e992f90172171c25881d500aa487c97586a10522001c056888106360afc387881102a60cec41e824f23b102e697b92c30ba645a4001839325f6047c15580071101018603080b909623d2c08f41538dca1de42f240b981ba07ac05c8368823f03f462540b98b96170c2e380fd0171035e06b8c4a80c3054c04681d700c20e4c0a9811f0119035e2e185df01ad047e20e8091006e03dc7a5811f0352056405c94d50ebe1a1440441598d0601ec1b1411f823e061c060411f883a3d2c048811f18ce02e20a9c0610726107407e8b0c829b3cd439d41358ea22552030c135006e03f40a68f4b011a1cec12480dd0b8e12c40ea87990b5e0184135414d81fa076c0a693590e75053621993050d12007433d8152826b03f404886b91e96053409a916c829b03f435c8f4b0e7602340a6867b0d12054e0238dac829b03f47a5809102a6053435c805501720efc0d94153800e165c34b815311020aac02a9264829b05340a9c09122dd053607e800714ea49b20a5c5b72a7214e20a2c0ed26b23d2c04880fd02831cec625813b83ca023209ad30524d61cec6258d5882034bec97a92f9209a264c8ec40ed81da3d2c0de8197036903b678280ec81ff054c01d40ed81fe3d2c009878702023d2c3c380ed22d245b400981bd001a503c2d4949f05f64e2c25d868f22e23ba4aa240ed9e961e1c00981bd1b0e00dc265800d0d120734871930325ee0404a0786690dd6029ca4f93cd05f6014c9c5868f15165bd45528497111a09c407641018596271a07fc1bd1e0a3d2c009851f0f0d033606685b90621013e027949d265103b667c8aff1a76095c69940e181c20fac1f4928281c340cc1f3902e81a71af46d4409f82e2)))) (q (q (ReplayFast.packedGroup 6 0xf41d392530ba6046203cc0c31e962afc9368d8724a60fd47a5928700060e6c1da8079013646843f180c98486018a04dcf4b027a361c9298003006e132c04d9599179e12dc93a40799e9649b46c39253250e174c001839b229a00ec0138078818701341d7841d1e96025c39d81a302ca04ea060c0fd27e902fe3d787450a461db44948923122e070c3388724814b0cb409b409f81ba255a04ec39903d9025619683d080eb168c03a408f886a055a01ac23b006a027a021c1a1001a540c0498042811717c4085408989c2042a021c08900861a0c006800727ea022c052801b0f4614440d580ef00f611aa045c007023a010c48c80a508b10226021800d000e011c01e8093023a2c9c9fa8f151c8e022cb6a80c109c217c40019317011e1b94258838a808700340038b01023a4fd468e8e470f32010c0aa80c12daa5014023803d09c2000c0478b268087010c006868302ce0222021c00d27ea2c04003846b008e076c02180c9085e115c0a2408f800e0544171826917f902260ed825a8103000c0c8808e80d32544100907a80b71c1455e8330803702440f2401580c601a43e98f4b003e018c00a8d8700b5005600d8069001a018c0f981e7002a336c543800d00c607cc493808901d20d34177803480d3391c034809329b901a60068063003607cc0f3841919b62a1c13c8e47011a020400f8d8700d22fcc04a84d7138a2f92034c01f001a018c00d81f303ce106466d8a87002a391c046809d17562ae42978d352a0a233c33d806901120b7c074409d9c8e023400d81e7001a018c0f9841919b61b0c6818a87002a09e43a3971510a2248c3b6850f025a0d2c044838a812b2b1c1818bf28113018c3af80b329aa03ac0d882ef03910206a218062803700540068197010208ea00ac063012a00340fa8d2b193e00540a3801b1a82391c0cb86cd04721154028808880c7024c031809d001a014c9c58b21178602fc00f82690186276205fc0bf05de3d2ca998012819f014c2c640bf80c60d3a04ec09d00c64daa04ec09d00c64f7405f863f146502fe031800d00a64e2c5908bc3017e2774061c333001502fe03183550f3200345e1938b16420d3c16f80531c8e18d404e82710bc223ec26b8c7d199902760318e47001a02344f5809d16f2024c00f844117860d3c029938b05be2acc5908d350666541429788cf0cf601a204ed3dd00c7018c0cd40698d86247449581f127f9018e0498063001a0cf419f8335164201a404e89dd04ce279204ece470c6a1b0c05f826714c600c452c82ef14c64fd43bb8aa7013a2a7205fc6c3144a00c451182ef27ea1ddc5198a2f013b135c36f40699c8e18d436182e704e209942f08cb10062329c0b7826504e2391c31a87af05de03d49fa8ccd0c7e14bc0344063801a0274049801f067a018a04ec0931c8e003419f833505c22c841778e47011a1b0c5b7801f27ea1ddc63c89cf13f61b7a031cab304d2276202dc4190445005e1428287002e57c201ac89b04a21aba002c6b901da030c0488f4b000a00d4749916b125e205c40988f726c64bf435c848f25ea125cb04859312b21aea01acbd701f611ac21e40059e96024435c80c3128a001404e8bb0800b1ae47a580ed000a125c24c92f4800b030c0028091006a1cec60280bf00c6009c4a2828d102e23dc40c93e510224dcc09385930d9e165c08f80371426053402d80d101aa14dc06740d5a5fe49a497e867b079d033e3b0852325ae55748ee40638122030c4a2803522d645c424c8f4b22da16dc8b787610202164a01acf4b189500160488005019e05ec08b8180800b02444a2800500c645ac8b8916722da16dc091890712124d8c9de916f0ec2035c04881bd0069018e048800501aa1e1c03140d58122001401389450b7203540e792650d4a49ba06ac5b90122001421889450306009c412881711ee03e406a92f0800b10c44a2803b0012438487190dd20ee03fc2db869704de29d4482890f040a224c40d8825000a35340848a6509de435a0bdc17b22d9045e2188091128a033c2dc81830e32499408b9268830723fc979418186ee00ea0bdc19f228505b60498aac810f021c1d2816b97ae0cf40d041698126345209acc6b2d31006600c81348073006401c4163803206ea0b0c01927c1057600c817a82b300642d840af803202ba0a9c0192c5d053600c9548829300646ae4143803252e2075c01901d5050615a80f8825b04b45f6826d17cd033692f867924c102de00f8b87172a27b455a81131705029e20e804c811703043618d0e80a3171c1014029a09a00a482a80510e2e3d2c8284051a0a605347f2802920aa03b40488ffd125e20649f28b43209a125c6d280a9203e0344090881711ee22c4238904b0b261d743b0904f093e506c25a95f509cd00a60488f4b1ffa05347f2802900a2052404540519ffa41442e3814d1fca4134154829d055e40a480f9037040601441cc823d2081022e0a68fe5011612143f54029872641447fe85c70d7205347f28141209a03b482980290eba029c80f80a9053a022c4128485091612544088813209620dc9b195550e1e55e42c785970b9e174431e867704fe0a6c06640a78eba414c3558051206e1d9c1d4904e80a31aac0c18ffd0b72171c0a68fe5028203b40ea8203090a12ac252870f03fa296c05b80a7183a2f4410e85cd0ba6) (ReplayFast.packedGroup 6 0x10a032c08500c6010c0298c23066a021404b806500de03541348ae1192614bc06f4085817e010c28780cd067a4f6c16b8084819b143c021852d0a421d3461340bf8086033406c80bf01c2014c06b40e184e201ba06cd4a3017f010c06c80bf271633ba05fc0d9008602fc0298af0817f010c04b806f27ae0364070899f1192242c9af88c7048605cc3dc80d5293e391c6118cdf0c1a0c8c3a380bf02661dbc49d89370de21bbc49a40e180de09c45c040d980860364070938b00de09c45ca40e180860364029806f01c209c455a40e181b2010ca4f809700de090c03280d501be09c45c140dfa7ae2324485935f118e21440b987b902661dbc7a1893b276e01b405493290ff220a205fc8510f7204cc3a393b70ede08d419680be81b3010ca4f809700de4f5c464890b26be231c121817300a64e2ca818d1d18460bdc306934306461bd40a1885100ca025c03787b901aa34944d08af919ea04cc3a393b70ede08d405fc93b0c9e4fbc34c811480cb0364006800701b2281c05f80e7090a01bc04b8c2306460d04a818337184a0194a688c1681b3036405f848500de025c02989df15c205cca4f8af31c8e4e2c3068b030fda1d1ca678323069e0b7c17788d681b302fc00380d9140e014c4ef40d984d201ba05fc0bf0459035e00a89c6817f02fc066d38b008502fe24281210ac2025c26e870f0a5201bc04c80d7017e18ec06640bf837a02fa06bc06f01ae0e545ca40d78e1e1214372879d012d02fe06a8007012e30945ca8d1714a201c46118323066a2dd467e406f817e001c061809701ae01d406c805b009a026c19a833d013e01bc05640d9812e001c06180d700ea308c02d804d0136018ca4f809f00de014c05640d7800e4e2c061409781ae036416f809704fa34da04bc0df15fa344404b8a4b04d2044c64d949f19ed037e17580d981b22e3c04b82711495036617b800481af001c60f40d5a8f602fa068ca79269a537a066c6e52a164c72065d07d055a461a062c04700c503062a880c10b1502de062801e8127024c05b4073812601ca00fc093003d009604980248187024c08e40c1812629aa05fc093114502e60498bde815b024c57f40ab812633aa053c09314c5027e0498cf8813b024c68d409b8126293204bc0931a65020e0498aaa80ff024c52c407d812628d203cc09314f901de0498cb080eb024c69d40678126334a02ec09315d5016e04989a2809b024c4d3404b8126344a01fc0931a5d00ee120804280730e6c0498679016204740de8013101200b6165801680573d2c087402194a2292c4ef893b1479003e02583af07be0162002c091004200e4002802b0076003c7a5802d2aa6038404c403b9e9602641f383dd24ba554c66c402d8222016a015c0390056024c016803b007e354a01dc587072d00b66c394a700c500ae01080390236000c7a5802b24be0e6c01e8689074e3d2c066802d0e765a4caa9840f10e20e5a016c3a704ea04c4a1c402b8042000c7a5800f02160e6c0ad8098801f551c02e809e800b000c7a580ed24d6450c2da804d000a018403e924107260e9c114924d0ba6003c04e8881096a12dc62a959924c9003e9ac8c4a800b495c311835b228605d47a5926b0b6a3ca4001803b004e001409080772c82204400787170e221c74625872924ca122ca928393074e49342e98273101e19c4449885f004e188c0ba80ab096e3edc34f802b08ca0dfc15381dd09ee00b405f812502bd003e7a5926b228600ec0139257000a048403b964110264d8c40893730c4616d40018067031e49341d38d872a4a10249378945180a54f4488807502960ae400792650d7649a424f8c310c76071203bd143040a08ac041807f0051019e0138f4b24d6121424b848b019649bc93287eb06c20e4cb02924c800b00ec0018077000a125c24a926f2aa649a2002d14300ce00a401d8f4b24d601e4937832f00ea0e4c3b0800480f3450c01d80271e9649ac2da80a7000e219a03bd14300763d2c93585b500061c3c62585c72aa649a409484950016080c8f88293167101367a5926b0b6a450c0768003009a49bcaa9926900ee00ec0138495012e026c03c80a790264d8c7a5926b01c602ac0c7926506c2493204dc86722f60814532802880f300ec2e391430e1e01e414982af013501e63878495004e171c7a5926b104a2ce440c91f100f2026e101800a812f0484aa382d880f34f94157817c80ef3d2c026935924dd013693585b5228603b400186b90e2e1cec02692690ec2124c03a8061248208a405c40758d72450c01d89451921013607680df24ca12240a0803b095a01dc0568e1e8073008404b8f4b03ca3d2c1d780a70e76025c001804d02f204e46c385470182573c10f885b044e0fb42f140219e9601e49308021075e013405383630e76068c04b816302ca0232010d26d013600847a592871b0e494c2e98003073601e4930914d0b72011401c801d0e76068c09e8165099601d406f9275091212dc9fb8dd3153e22bc21c958080eb49b42c38093287100e69368021008a361c0018f4b2aa64a0c2c380c30aee059426580750b8e494c001926d035e1ca401c9275096e0c7a061c00324da4a0c2c3857701b22f1a010cf4b1ac2059409e80211a32161a04dc04724da3d2c9438003073600f203ccf4b250e030c9368003073601e40de914d0b72)) (q (ReplayFast.packedGroup 6 0x391c04093f5025d003e04880050006002c02080fd01ee012c3af8153015e02d40db800e800b000c07e8f4b0035000e0488f4b05ee002ca9280050016008400a803d128a00fc1cd8002802b0bdc00580bc8023002c1c48c490511002e7a5800b01ba391c00880050042002c13e8047008a4fd41a78357066a1e6400a8013280a007c0468b9f0702305455b82e308821ffc5cb401586ae1e6c9fa80f7003a00a402b401181fa002e0058021008e03a2005c05300160bdc064400b81220bdc0108031001600449ee938b0ee61df400c80148023008401882ef17ae0cfc723800b0dca0d3401a832b1dca004433d801f004a028c0274019805a004a005c091001605ac067400b86be0084120834d066a35f45ff82ef05ee0bec022803500461ca43b4868f162a05642c481b9003208dc009802f0015008e04c83af065600441f58ee8802f005c01140338152008a014c07b004500060008420804f07bc011401d84860572008c001132d003e1268022801b00048bc400b800245da004ce47016d0006007800100123d2c010800b055e0ebcb4b800d00dd0026a928009001f04e400081850075002600080210256002a000c021001a06147a58001000e00241d7806101fa0014148932d00dd00260c28001000e008420e80fd01e20012003c0f701fa00ca000c04d02d606140268009001e3d2c010800d00220e4c1d783a7003a5a5c00f81d700023fac87c80d30146056c03c40019e965a5c00685b9004e00049c780b110260dd486740018b723d2cb4b8007001a06140148fdb1fd23f8c0ca95e711c2000442f817f03bd009e7f690e50ea6434a00ecf4b00420a7400e9023247601ac04c401d80420a740138007001a16e4b20881326c6007433d801f04e606540eb918a803b4894ad5920c80235494004400f9c8e0142004c04d1e9600840c280db001e3b94195867b0022002414f801d02d63f7200ec021053e001c0068c8900d6094c40a86c31545004615a8276801f013402c816b074e0ebc1c98f4b000e0084006818500b6007c06181d7101208ec49c809912be130c007801d00121c5c02e858f11d6206c8bd8fe700223f8a00ecf4b000e00840068185056a09cc00e80bb0072411202ecf4b000e00840c283c92112092c87c4059809a05ac02c405b826a0ad4b4b4059809a06141b280430b42168c404823b05160a1c5df81ff059e5872026c021000a08041548f4b001a54941d7969700dd00ce019804b008500ce059803302920d0c01b805a809713c402f400d839a3d2c0098e47037a061400680630396001400bc0fd05de4e2ca4f8021002e33a43478ee48063527c0114025810601fc0b68031014d008e03194831c8e008c0258024804701940118058804b3354026802480b3391c02c800700d2009402e8c0d0186304c50280f301ce044c60140258096009202ec06300b2001ca41805300d2335c519806700ba2ba2034c0d100c60bdc1b98d6904fa039c1918c0d0186281408187b90ab2300a02ec113197901667238cb3009632bca418062804b009466e404b804a013402c805315de018c0bb8cb50206012c3db82f7069e0c8c2ac8cc280b301340128007182501363e08d1d00c5012e01280631472001c502833f1ad10096012804b000e2812025c0251452009451b802100fa10d431d950500a62772012c04b004a014c0038c10804b012c02680530049013603180591196245c045804c80b311040b9814f01310136031808900960084361872d05be2a3c021404b82e60134576805d0882031457185f1009601643c98a310131013604c817300c610dc038814f000e095c464890b00d2013460881771965013631d852f009901a6031802502ee01da032c0071819000e034800280b70c3416d94d480b3138437c404f875e03b2024c1ad009101363bf802080971b0c010403f8402032a010c08f0042021403280f3015a00fc04e8447009601c4aff80911e964fd417b80870172016201fc08f00960134039804f00421f3403283f3018238e4056850f0a8600fc1db81051172201ca779526809f00840688097172a01d41388064809b0084aff80d1090a1b94306806527ba4fd41918e390a1e023c026805b00ea00943d7950b067a0cd4056809f02de520c17783470e8e040c052809513a6018c0558981121602840368243018e078400e80e5009d023e01080f30042019413893dd01a2010ca418335012502169e6802080df011c00f406580ca57fc010406580420344528806501e6277c29b8a4080cb0194177808e80cb025c4f6809b176a00849ee802127ea183404b89ed14760b9437a809b0be6021401087cd01a22944032806f066a28fc0b48a3d00261d1c9a580a9148a542c26f810c81531f3430193cd0856041a04bc2f7011f4fd40104085a9de0082037c09b0042034452887b101aa302c5208a430c760fec32a8a490d02180c47c95c3148901960038a068043010c9c580bf00860084a4f8023866a308c031402180ca294403780d5012e277c69a88c710a214bc0b88085128e250c3dc8007147a1d1c0108103065a211c3128701011e18e4339823500464edc34e958d01521f7c41b945b101d02160328043010a4e2c5284085812e019405f89df008601bc06a8257147a527c19a8a2104ce308c4f6406580de09a4021808500ca4e2c65040bf80a6) (q (ReplayFast.packedGroup 2 0x3438684e10119001e1ab879b000603240058026800b000c005803d00560022000c00b007a00840008e470016000c09f8091177e03f46c382ef002100060488e470016000c09f800100920232001c091000a090409c8002800b0244002800f0006002c07e80f7006e008402a800700960584263841d0016) (ReplayFast.packedGroup 1 0x218091000e0bbc0008e4727161b9400180c900620014005803d027e361c00b80330026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34188 : (runProg 6 (evenMask 217) (s34188,get4 s34188 0) p34188).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h68 h72 h76 h88 h90 h96 h98 h102 h108 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u96 (R u79 (R u76 Z790 76) 79) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34188 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R Z6912 u108 108),(R u1 Z3 1)⟩,⟨Z1074,(R Z4782 u72 72),Z7587,Z1074⟩,⟨Z2006,Z5317,Z2006,Z2006⟩,⟨Z2672,Z5833,Z2672,Z2672⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z3683,Z7052,(R (R (R Z295 u66 66) u72 72) u102 102)⟩,⟨Z1273,(R (R Z4875 u72 72) u102 102),Z7682,Z1273⟩,⟨(R Z2134 u97 97),Z5408,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2880,Z6103,Z2880,Z2880⟩⟩,⟨⟨Z618,Z3837,Z7176,Z618⟩,⟨Z1452,(R Z5113 u90 90),Z7829,Z1452⟩,⟨Z2338,(R Z5544 u90 90),Z2338,Z2338⟩,⟨(R u127 Z3051 127),Z6323,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4297,(R Z7288 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1791,(R Z5222 u90 90),Z1791,Z1791⟩,⟨Z2477,(R Z5758 u102 102),Z2477,Z2477⟩,⟨Z3226,Z6627,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3505,Z6967,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u24 Z1090 24),(R (R Z4799 u72 72) u90 90),Z7614,(R u24 Z1090 24)⟩,⟨Z2034,(R Z5337 u90 90),Z2034,Z2034⟩,⟨(R u49 Z2705 49),Z5853,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3710,Z7103,(R u24 Z356 24)⟩,⟨Z1298,(R Z4893 u72 72),Z7715,Z1298⟩,⟨Z2168,(R Z5430 u90 90),Z2168,Z2168⟩,⟨(R u49 Z2932 49),(R Z6151 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z671,Z3868,Z7198,Z671⟩,⟨(R Z1499 u95 95),Z5156,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2357,(R Z5568 u90 90),Z2357,Z2357⟩,⟨Z3091,Z6447,Z3091,Z3091⟩⟩,⟨⟨Z926,(R Z4395 u90 90),(R Z7341 u118 118),Z926⟩,⟨(R (R Z1844 u4 4) u34 34),Z5244,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u113 Z2526 113),Z5779,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3254 127),Z6659,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,Z7002,(R u65 Z130 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R (R Z4817 u72 72) u90 90) u102 102),Z7636,(R (R Z1128 u88 88) u118 118)⟩,⟨Z2050,Z5361,Z2050,Z2050⟩,⟨Z2773,Z5870,Z2773,Z2773⟩⟩,⟨⟨Z455,Z3747,Z7121,Z455⟩,⟨Z1343,Z5069,Z7773,Z1343⟩,⟨Z2214,(R Z5479 u102 102),Z2214,Z2214⟩,⟨Z2977,Z6199,Z2977,Z2977⟩⟩,⟨⟨Z715,(R Z3986 u72 72),Z7230,Z715⟩,⟨(R u96 Z1542 96),Z5182,(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2374,(R Z5589 u102 102),Z2374,Z2374⟩,⟨(R u63 Z3125 63),Z6519,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z972,(R Z4617 u102 102),Z7416,Z972⟩,⟨Z1892,(R Z5277 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2569 113),(R Z5796 u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z6691,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3644,(R Z7032 u118 118),(R u65 Z233 65)⟩,⟨(R u24 Z1185 24),(R Z4842 u72 72),(R Z7665 u118 118),(R u24 Z1185 24)⟩,⟨Z2096,(R Z5388 u102 102),Z2096,Z2096⟩,⟨(R u127 Z2841 127),Z6071,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z512,Z3793,Z7154,Z512⟩,⟨Z1396,(R Z5088 u90 90),(R (R Z7810 u108 108) u118 118),Z1396⟩,⟨Z2259,(R Z5511 u90 90),Z2259,Z2259⟩,⟨Z3012,Z6232,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z747 79),Z4178,(R Z7263 u118 118),(R u79 Z747 79)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5203,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2400 u102 102),Z5668,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3194,(R Z6595 u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4758 u72 72),Z7476,(R u68 Z1012 68)⟩,⟨Z1932,Z5300,Z1932,Z1932⟩,⟨(R u113 Z2632 113),(R Z5812 u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,Z6890,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3460,Z6916,(R u1 Z7 1)⟩,⟨(R u24 Z1078 24),(R Z4786 u72 72),Z7601,(R u24 Z1078 24)⟩,⟨Z2015,Z5321,Z2015,Z2015⟩,⟨Z2687,Z5839,Z2687,Z2687⟩⟩,⟨⟨Z300,Z3690,(R Z7066 u118 118),Z300⟩,⟨(R Z1285 u90 90),(R Z4880 u72 72),Z7686,(R Z1285 u90 90)⟩,⟨Z2139,Z5413,Z2139,Z2139⟩,⟨(R (R Z2908 u88 88) u118 118),Z6112,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z632 15),Z3845,Z7181,(R u15 Z632 15)⟩,⟨Z1471,Z5124,(R Z7833 u108 108),Z1471⟩,⟨Z2344,(R Z5549 u90 90),Z2344,Z2344⟩,⟨(R u127 Z3062 127),Z6347,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z885,Z4303,(R Z7292 u118 118),Z885⟩,⟨(R Z1812 u97 97),(R Z5228 u90 90),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R Z2503 u80 80) u108 108),Z5764,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨(R u63 Z3232 63),(R Z6635 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨Z88,Z3524,Z6975,Z88⟩,⟨Z1094,(R (R Z4804 u72 72) u102 102),(R Z7618 u108 108),Z1094⟩,⟨Z2038,Z5342,Z2038,Z2038⟩,⟨(R u49 Z2719 49),Z5857,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3722,Z7107,(R u1 Z414 1)⟩,⟨Z1302,(R Z4899 u72 72),Z7720,Z1302⟩,⟨Z2172,Z5444,Z2172,Z2172⟩,⟨(R u113 Z2946 113),Z6159,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z689,Z3876,Z7216,Z689⟩,⟨Z1507,(R Z5160 u102 102),Z1507,Z1507⟩,⟨Z2361,(R Z5574 u90 90),Z2361,Z2361⟩,⟨Z3095,Z6465,Z3095,Z3095⟩⟩,⟨⟨Z948,(R Z4414 u90 90),Z7374,Z948⟩,⟨(R u68 Z1851 68),Z5252,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2531 113),Z5784,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R Z6667 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),Z3578,Z7013,(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u24 Z1136 24),(R (R Z4821 u72 72) u90 90),(R Z7641 u118 118),(R u24 Z1136 24)⟩,⟨Z2062,Z5376,Z2062,Z2062⟩,⟨Z2777,Z5922,Z2777,Z2777⟩⟩,⟨⟨Z476,Z3759,Z7125,Z476⟩,⟨Z1366,Z5073,Z7781,Z1366⟩,⟨(R Z2238 u108 108),Z5492,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2984,Z6207,Z2984,Z2984⟩⟩,⟨⟨(R Z719 u80 80),(R Z3998 u72 72),Z7234,(R Z719 u80 80)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5189,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2380,Z5614,Z2380,Z2380⟩,⟨(R u63 Z3136 63),Z6571,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z979,Z4661,Z7427,Z979⟩,⟨Z1897,(R Z5282 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2576 113),(R Z5800 u102 102),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3298 127),Z6699,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z247,Z3652,(R Z7036 u118 118),Z247⟩,⟨(R u24 Z1192 24),(R Z4860 u72 72),Z7669,(R u24 Z1192 24)⟩,⟨Z2108,Z5394,Z2108,Z2108⟩,⟨(R u127 Z2850 127),Z6079,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3799,Z7160,(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1418 u12 12),Z5098,(R Z7817 u118 118),(R Z1418 u12 12)⟩,⟨(R Z2266 u12 12),(R Z5516 u90 90),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3016 u90 90),Z6260,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z753 79),Z4194,(R Z7273 u108 108),(R u79 Z753 79)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),Z5207,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5675 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3198,Z6603,Z3198,Z3198⟩⟩,⟨⟨Z1025,(R Z4768 u72 72),Z7485,Z1025⟩,⟨Z1939,Z5304,Z1939,Z1939⟩,⟨(R u113 Z2636 113),(R Z5816 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3392,(R Z6896 u108 108),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3488,Z6929,(R u1 Z15 1)⟩,⟨Z1082,(R Z4791 u72 72),Z7605,Z1082⟩,⟨Z2025,Z5325,Z2025,Z2025⟩,⟨Z2694,Z5845,Z2694,Z2694⟩⟩,⟨⟨(R u15 Z315 15),Z3696,Z7081,(R u15 Z315 15)⟩,⟨Z1290,(R Z4885 u72 72),Z7702,Z1290⟩,⟨Z2146,Z5417,Z2146,Z2146⟩,⟨Z2912,Z6135,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z647 79),Z3854,Z7185,(R u79 Z647 79)⟩,⟨Z1481,Z5136,(R (R Z7844 u108 108) u118 118),Z1481⟩,⟨Z2349,(R (R Z5555 u90 90) u102 102),Z2349,Z2349⟩,⟨Z3079,Z6428,Z3079,Z3079⟩⟩,⟨⟨Z889,(R Z4334 u102 102),(R Z7330 u118 118),Z889⟩,⟨(R Z1817 u97 97),(R Z5232 u90 90),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2510 49),Z5770,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3240 63),Z6643,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R Z113 u4 4),Z3546,Z6979,(R Z113 u4 4)⟩,⟨Z1108,(R Z4808 u72 72),(R Z7623 u108 108),Z1108⟩,⟨Z2042,Z5348,Z2042,Z2042⟩,⟨(R u113 Z2744 113),Z5861,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3730,Z7112,(R u65 Z437 65)⟩,⟨Z1306,Z5057,(R (R Z7725 u108 108) u118 118),Z1306⟩,⟨(R u98 Z2182 98),Z5451,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨(R u113 Z2955 113),Z6167,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z694,Z3881,Z7221,Z694⟩,⟨Z1518,(R Z5164 u102 102),Z1518,Z1518⟩,⟨Z2365,(R Z5580 u90 90),Z2365,Z2365⟩,⟨Z3110,Z6491,Z3110,Z3110⟩⟩,⟨⟨Z960,(R Z4554 u102 102),Z7385,Z960⟩,⟨(R u98 (R u68 Z1860 68) 98),Z5257,(R u98 (R u68 Z1860 68) 98),(R u98 (R u68 Z1860 68) 98)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z5788,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨(R u63 Z3266 63),(R Z6675 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3589,Z7019,(R u1 Z201 1)⟩,⟨Z1171,(R (R Z4825 u72 72) u90 90),(R Z7655 u108 108),Z1171⟩,⟨(R (R Z2078 u72 72) u102 102),Z5380,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u63 Z2808 63),Z6036,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z482 u12 12),Z3763,Z7142,(R Z482 u12 12)⟩,⟨Z1375,(R Z5079 u102 102),(R Z7798 u108 108),Z1375⟩,⟨Z2244,Z5501,Z2244,Z2244⟩,⟨Z2990,(R Z6215 u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z726 15),(R Z4018 u72 72),Z7240,(R u15 Z726 15)⟩,⟨(R u96 (R (R Z1654 u88 88) u95 95) 96),(R Z5194 u90 90),(R u96 (R (R Z1654 u88 88) u95 95) 96),(R u96 (R (R Z1654 u88 88) u95 95) 96)⟩,⟨Z2387,(R Z5622 u102 102),Z2387,Z2387⟩,⟨(R u127 Z3162 127),Z6579,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u24 Z988 24),Z4710,Z7436,(R u24 Z988 24)⟩,⟨(R (R Z1918 u97 97) u102 102),Z5288,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u49 Z2596 49),(R Z5804 u102 102),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3318,Z6707,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z262,Z3663,Z7041,Z262⟩,⟨(R u24 Z1201 24),(R Z4866 u72 72),(R Z7673 u108 108),(R u24 Z1201 24)⟩,⟨Z2113,Z5400,Z2113,Z2113⟩,⟨Z2860,Z6087,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z551 79),Z3813,(R Z7166 u108 108),(R u79 Z551 79)⟩,⟨(R u96 Z1427 96),(R Z5102 u90 90),(R Z7821 u118 118),(R u96 Z1427 96)⟩,⟨Z2301,(R Z5522 u90 90),Z2301,Z2301⟩,⟨(R u63 Z3023 63),(R Z6276 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4206,Z7277,(R u15 Z762 15)⟩,⟨Z1773,Z5212,Z1773,Z1773⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5690,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3202,(R Z6611 u108 108),Z3202,Z3202⟩⟩,⟨⟨Z1048,(R Z4772 u72 72),Z7571,Z1048⟩,⟨(R Z1950 u34 34),Z5308,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2664,Z5821,Z2664,Z2664⟩,⟨Z3412,Z6901,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,Z6939,(R u65 Z26 65)⟩,⟨Z1086,(R Z4795 u72 72),Z7609,Z1086⟩,⟨Z2030,(R Z5330 u90 90),Z2030,Z2030⟩,⟨Z2698,Z5849,Z2698,Z2698⟩⟩,⟨⟨(R u79 Z343 79),Z3703,Z7099,(R u79 Z343 79)⟩,⟨Z1294,(R Z4889 u72 72),Z7711,Z1294⟩,⟨Z2155,(R Z5424 u90 90),Z2155,Z2155⟩,⟨(R u49 Z2921 49),Z6143,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z658 79),Z3861,Z7190,(R u79 Z658 79)⟩,⟨(R Z1494 u95 95),Z5152,(R (R Z7848 u108 108) u118 118),(R Z1494 u95 95)⟩,⟨Z2353,(R Z5561 u90 90),Z2353,Z2353⟩,⟨Z3086,Z6439,Z3086,Z3086⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),Z4358,Z7336,(R (R Z915 u66 66) u90 90)⟩,⟨Z1826,Z5237,Z1826,Z1826⟩,⟨(R u49 Z2518 49),Z5775,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z6651,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3560,Z6988,(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4812 u72 72),Z7629,(R (R Z1124 u88 88) u118 118)⟩,⟨Z2046,Z5353,Z2046,Z2046⟩,⟨Z2764,Z5866,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z447 65),Z3741,(R Z7116 u118 118),(R u65 Z447 65)⟩,⟨Z1311,Z5061,Z7729,Z1311⟩,⟨Z2197,Z5470,Z2197,Z2197⟩,⟨Z2965,Z6176,Z2965,Z2965⟩⟩,⟨⟨Z702,Z3885,(R Z7225 u118 118),Z702⟩,⟨(R u96 Z1530 96),Z5177,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2369,(R Z5584 u90 90),Z2369,Z2369⟩,⟨(R Z3120 u108 108),Z6507,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z967,Z4579,(R Z7395 u118 118),Z967⟩,⟨Z1874,Z5273,Z1874,Z1874⟩,⟨(R u49 Z2545 49),(R Z5792 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3272 63),(R (R Z6683 u108 108) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3596,(R Z7028 u108 108),(R u65 Z225 65)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4835 u72 72),Z7661,(R (R Z1179 u88 88) u95 95)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5384 u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u63 Z2826 63),Z6056,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3769,Z7149,(R u76 Z486 76)⟩,⟨(R Z1390 u95 95),Z5084,Z7802,(R Z1390 u95 95)⟩,⟨Z2250,Z5506,Z2250,Z2250⟩,⟨Z2997,Z6223,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z732 15),(R Z4046 u72 72),Z7245,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5199 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2396 u102 102),Z5639,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3166 127),Z6587,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z1005,(R Z4751 u72 72),(R Z7469 u108 108),Z1005⟩,⟨(R Z1923 u97 97),Z5294,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2621 113),(R Z5808 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3325,Z6884,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z270,Z3672,Z7047,Z270⟩,⟨Z1235,(R (R Z4871 u72 72) u102 102),(R Z7678 u108 108),Z1235⟩,⟨Z2122,Z5404,Z2122,Z2122⟩,⟨Z2871,(R Z6095 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u76 Z594 76),Z3827,(R Z7170 u118 118),(R u76 Z594 76)⟩,⟨(R u96 Z1438 96),(R Z5108 u90 90),(R (R Z7825 u108 108) u118 118),(R u96 Z1438 96)⟩,⟨Z2318,(R Z5529 u90 90),Z2318,Z2318⟩,⟨(R u63 Z3037 63),(R Z6288 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4250,(R Z7284 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1786,Z5218,Z1786,Z1786⟩,⟨Z2466,(R Z5753 u102 102),Z2466,Z2466⟩,⟨Z3216,Z6619,Z3216,Z3216⟩⟩,⟨⟨Z1063,(R Z4777 u72 72),Z7581,Z1063⟩,⟨Z1990,Z5312,Z1990,Z1990⟩,⟨Z2668,Z5826,Z2668,Z2668⟩,⟨Z3418,Z6906,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,Z6913,(R u1 Z4 1)⟩,⟨Z1075,(R Z4783 u72 72),Z7598,Z1075⟩,⟨Z2007,(R Z5318 u102 102),Z2007,Z2007⟩,⟨Z2673,Z5835,Z2673,Z2673⟩⟩,⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),Z3684,Z7057,(R (R (R Z296 u66 66) u72 72) u102 102)⟩,⟨Z1274,(R Z4876 u72 72),(R Z7683 u118 118),Z1274⟩,⟨(R Z2135 u97 97),Z5409,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2891,Z6104,Z2891,Z2891⟩⟩,⟨⟨(R u15 Z621 15),Z3841,Z7177,(R u15 Z621 15)⟩,⟨Z1468,(R Z5114 u90 90),(R Z7830 u118 118),Z1468⟩,⟨Z2339,(R Z5545 u90 90),Z2339,Z2339⟩,⟨(R u127 Z3056 127),(R Z6332 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4299,Z7289,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1796,(R Z5223 u90 90),Z1796,Z1796⟩,⟨Z2478,(R Z5759 u102 102),Z2478,Z2478⟩,⟨(R Z3227 u118 118),Z6628,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z6968,(R u1 Z40 1)⟩,⟨(R u24 Z1091 24),(R Z4800 u72 72),Z7615,(R u24 Z1091 24)⟩,⟨Z2035,(R Z5338 u90 90),Z2035,Z2035⟩,⟨(R u49 Z2706 49),Z5854,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3713,Z7104,(R u24 Z369 24)⟩,⟨Z1299,(R Z4894 u72 72),(R Z7716 u118 118),Z1299⟩,⟨Z2169,(R Z5434 u102 102),Z2169,Z2169⟩,⟨Z2935,(R Z6152 u108 108),Z2935,Z2935⟩⟩,⟨⟨Z682,Z3873,Z7199,Z682⟩,⟨Z1500,(R Z5157 u102 102),Z1500,Z1500⟩,⟨Z2358,(R Z5569 u90 90),Z2358,Z2358⟩,⟨Z3092,Z6448,Z3092,Z3092⟩⟩,⟨⟨Z939,(R Z4409 u90 90),Z7350,Z939⟩,⟨(R u98 Z1845 98),Z5246,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2527 113),Z5780,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3255 127),Z6660,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3572,Z7006,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1129,(R (R Z4818 u72 72) u90 90),(R Z7638 u108 108),Z1129⟩,⟨Z2051,(R Z5373 u102 102),Z2051,Z2051⟩,⟨Z2774,Z5872,Z2774,Z2774⟩⟩,⟨⟨Z459,Z3749,Z7122,Z459⟩,⟨Z1344,Z5070,(R Z7777 u108 108),Z1344⟩,⟨Z2229,(R Z5480 u102 102),Z2229,Z2229⟩,⟨Z2978,Z6200,Z2978,Z2978⟩⟩,⟨⟨Z716,(R (R Z3993 u72 72) u90 90),Z7231,Z716⟩,⟨Z1546,Z5183,Z1546,Z1546⟩,⟨Z2375,Z5596,Z2375,Z2375⟩,⟨(R u63 Z3126 63),Z6523,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z974,Z4634,Z7419,Z974⟩,⟨Z1893,(R Z5278 u102 102),Z1893,Z1893⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z5797 u102 102),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,⟨(R u127 Z3295 127),Z6692,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3645,Z7033,(R u65 Z237 65)⟩,⟨(R u24 Z1186 24),(R Z4846 u72 72),Z7666,(R u24 Z1186 24)⟩,⟨Z2104,(R Z5389 u102 102),Z2104,Z2104⟩,⟨(R u127 Z2846 127),Z6072,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z524 15),Z3794,Z7155,(R u15 Z524 15)⟩,⟨Z1398,Z5092,Z7812,Z1398⟩,⟨Z2263,(R (R Z5512 u90 90) u102 102),Z2263,Z2263⟩,⟨(R Z3013 u90 90),Z6236,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z748 79),Z4189,Z7264,(R u79 Z748 79)⟩,⟨(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),Z5204,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102)⟩,⟨Z2401,Z5669,Z2401,Z2401⟩,⟨Z3195,(R Z6596 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4759 u72 72) u102 102),(R Z7479 u108 108),(R u68 Z1016 68)⟩,⟨Z1933,Z5301,Z1933,Z1933⟩,⟨(R u113 Z2633 113),(R Z5813 u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3376,Z6892,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3462,Z6919,(R u1 Z8 1)⟩,⟨(R u24 Z1079 24),(R Z4787 u72 72),Z7602,(R u24 Z1079 24)⟩,⟨Z2016,Z5322,Z2016,Z2016⟩,⟨Z2691,Z5840,Z2691,Z2691⟩⟩,⟨⟨(R u15 Z305 15),Z3691,Z7067,(R u15 Z305 15)⟩,⟨(R Z1286 u90 90),(R Z4881 u72 72),(R Z7687 u118 118),(R Z1286 u90 90)⟩,⟨Z2140,Z5414,Z2140,Z2140⟩,⟨(R (R Z2909 u88 88) u118 118),Z6119,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z3847,Z7182,(R u15 Z634 15)⟩,⟨Z1478,Z5128,(R Z7834 u108 108),Z1478⟩,⟨Z2345,(R Z5550 u90 90),Z2345,Z2345⟩,⟨(R u127 Z3063 127),Z6416,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z886,(R Z4314 u90 90),Z7323,Z886⟩,⟨(R Z1813 u97 97),(R Z5229 u90 90),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R Z2504 u80 80),Z5766,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨(R u63 Z3233 63),(R Z6636 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3525,Z6976,(R u1 Z101 1)⟩,⟨Z1095,(R Z4805 u72 72),Z7619,Z1095⟩,⟨Z2039,(R Z5343 u102 102),Z2039,Z2039⟩,⟨(R u113 Z2738 113),Z5858,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3725,Z7109,(R u1 Z415 1)⟩,⟨Z1303,(R Z4901 u72 72),Z7722,Z1303⟩,⟨(R u98 Z2179 98),(R Z5445 u102 102),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u113 Z2947 113),Z6160,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z690,Z3878,Z7218,Z690⟩,⟨Z1508,(R Z5161 u102 102),Z1508,Z1508⟩,⟨Z2362,(R Z5575 u90 90),Z2362,Z2362⟩,⟨Z3096,Z6468,Z3096,Z3096⟩⟩,⟨⟨Z949,Z4458,(R Z7378 u108 108),Z949⟩,⟨(R u68 Z1854 68),Z5254,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2533 113),Z5785,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z6668 u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z194,Z3579,Z7016,Z194⟩,⟨Z1155,(R (R Z4822 u72 72) u90 90),Z7642,Z1155⟩,⟨Z2064,Z5377,Z2064,Z2064⟩,⟨Z2778,Z6031,Z2778,Z2778⟩⟩,⟨⟨Z478,Z3760,(R Z7126 u118 118),Z478⟩,⟨Z1369,(R Z5074 u90 90),(R Z7788 u108 108),Z1369⟩,⟨(R Z2240 u108 108),Z5493,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2986,Z6208,Z2986,Z2986⟩⟩,⟨⟨(R Z720 u80 80),(R Z4002 u72 72),Z7235,(R Z720 u80 80)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5190,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2381,Z5616,Z2381,Z2381⟩,⟨(R u63 Z3140 63),Z6572,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u24 Z981 24),Z4663,(R Z7429 u108 108),(R u24 Z981 24)⟩,⟨Z1911,(R Z5283 u102 102),Z1911,Z1911⟩,⟨(R u113 (R u98 Z2577 98) 113),(R Z5801 u102 102),(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),Z6700,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨Z256,Z3654,Z7037,Z256⟩,⟨(R u24 Z1194 24),(R Z4863 u72 72),Z7670,(R u24 Z1194 24)⟩,⟨Z2109,Z5395,Z2109,Z2109⟩,⟨(R u127 Z2852 127),Z6080,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3800,Z7162,(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1420 u12 12) u32 32),Z5099,(R Z7818 u108 108),(R (R Z1420 u12 12) u32 32)⟩,⟨(R Z2267 u12 12),(R Z5518 u90 90),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3017 u90 90),Z6264,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4197 u90 90),Z7274,(R u79 Z755 79)⟩,⟨Z1765,(R Z5208 u90 90),Z1765,Z1765⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5676 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3199,Z6604,Z3199,Z3199⟩⟩,⟨⟨Z1031,(R Z4769 u72 72),(R Z7486 u118 118),Z1031⟩,⟨Z1940,Z5305,Z1940,Z1940⟩,⟨Z2647,Z5817,Z2647,Z2647⟩,⟨Z3393,Z6898,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R Z6930 u118 118),(R u1 Z18 1)⟩,⟨Z1083,(R Z4792 u72 72),Z7606,Z1083⟩,⟨Z2027,Z5326,Z2027,Z2027⟩,⟨Z2695,Z5846,Z2695,Z2695⟩⟩,⟨⟨(R u15 Z320 15),Z3697,Z7095,(R u15 Z320 15)⟩,⟨Z1291,(R Z4886 u72 72),(R Z7703 u118 118),Z1291⟩,⟨Z2148,(R Z5419 u90 90),Z2148,Z2148⟩,⟨(R u49 Z2914 49),Z6136,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z648 79),Z3858,(R Z7186 u118 118),(R u79 Z648 79)⟩,⟨Z1482,(R Z5148 u102 102),(R Z7845 u108 108),Z1482⟩,⟨Z2350,(R (R Z5556 u90 90) u102 102),Z2350,Z2350⟩,⟨Z3080,(R Z6432 u108 108),Z3080,Z3080⟩⟩,⟨⟨Z903,Z4346,Z7331,Z903⟩,⟨Z1818,(R Z5233 u90 90),Z1818,Z1818⟩,⟨(R u49 Z2511 49),Z5772,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),Z6644,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3547,(R Z6980 u118 118),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R Z4809 u72 72),(R Z7624 u108 108),Z1110⟩,⟨Z2043,Z5349,Z2043,Z2043⟩,⟨(R u113 Z2745 113),Z5863,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3733,(R Z7113 u108 108),(R u65 Z440 65)⟩,⟨Z1307,Z5058,(R Z7726 u108 108),Z1307⟩,⟨(R Z2185 u108 108),Z5452,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2956 113),Z6168,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z695,Z3882,(R Z7222 u108 108),Z695⟩,⟨Z1519,Z5173,Z1519,Z1519⟩,⟨Z2366,(R Z5581 u90 90),Z2366,Z2366⟩,⟨Z3112,Z6492,Z3112,Z3112⟩⟩,⟨⟨Z964,Z4558,(R Z7389 u108 108),Z964⟩,⟨(R u68 Z1863 68),(R Z5268 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2541,(R Z5789 u102 102),Z2541,Z2541⟩,⟨(R u63 Z3267 63),(R Z6676 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3591,(R Z7020 u118 118),(R u1 Z207 1)⟩,⟨Z1174,(R Z4828 u72 72),(R Z7658 u118 118),Z1174⟩,⟨(R (R Z2079 u72 72) u102 102),Z5381,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u63 Z2811 63),Z6040,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z483 u12 12),Z3764,(R Z7143 u118 118),(R Z483 u12 12)⟩,⟨Z1381,Z5081,Z7799,Z1381⟩,⟨Z2245,Z5503,Z2245,Z2245⟩,⟨Z2991,(R Z6216 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z727 15),(R Z4034 u72 72),Z7241,(R u15 Z727 15)⟩,⟨(R u96 (R (R Z1655 u80 80) u95 95) 96),Z5195,(R u96 (R (R Z1655 u80 80) u95 95) 96),(R u96 (R (R Z1655 u80 80) u95 95) 96)⟩,⟨Z2390,(R Z5624 u102 102),Z2390,Z2390⟩,⟨(R u127 Z3163 127),Z6580,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z998,Z4722,Z7437,Z998⟩,⟨(R (R Z1919 u97 97) u102 102),Z5289,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u49 Z2597 49),(R Z5805 u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z263,Z3665,Z7042,Z263⟩,⟨(R (R u24 Z1204 24) u32 32),(R Z4867 u72 72),Z7675,(R (R u24 Z1204 24) u32 32)⟩,⟨Z2115,Z5401,Z2115,Z2115⟩,⟨(R u24 Z2863 24),Z6088,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z556 79),Z3814,Z7167,(R u79 Z556 79)⟩,⟨(R u76 Z1428 76),(R Z5103 u90 90),Z7822,(R u76 Z1428 76)⟩,⟨Z2303,(R (R Z5523 u90 90) u102 102),Z2303,Z2303⟩,⟨(R u63 Z3024 63),Z6280,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4238,Z7280,(R u15 Z767 15)⟩,⟨Z1782,(R Z5213 u102 102),Z1782,Z1782⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5694,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3203,(R Z6612 u108 108),Z3203,Z3203⟩⟩,⟨⟨Z1051,(R Z4774 u72 72),(R Z7573 u108 108),Z1051⟩,⟨Z1977,Z5309,Z1977,Z1977⟩,⟨Z2665,Z5823,Z2665,Z2665⟩,⟨Z3413,Z6902,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,Z6943,(R u65 Z28 65)⟩,⟨(R u24 Z1087 24),(R Z4796 u72 72),Z7611,(R u24 Z1087 24)⟩,⟨Z2031,(R (R Z5331 u90 90) u102 102),Z2031,Z2031⟩,⟨Z2699,Z5850,Z2699,Z2699⟩⟩,⟨⟨(R u79 Z344 79),Z3704,Z7100,(R u79 Z344 79)⟩,⟨Z1295,(R Z4890 u72 72),Z7712,Z1295⟩,⟨Z2159,(R Z5427 u90 90),Z2159,Z2159⟩,⟨(R u49 Z2926 49),Z6144,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z659 79),Z3862,Z7191,(R u79 Z659 79)⟩,⟨(R Z1495 u95 95),Z5153,Z7850,(R Z1495 u95 95)⟩,⟨Z2354,(R Z5563 u90 90),Z2354,Z2354⟩,⟨Z3087,Z6440,Z3087,Z3087⟩⟩,⟨⟨Z917,Z4362,(R Z7338 u108 108),Z917⟩,⟨Z1835,(R Z5238 u102 102),Z1835,Z1835⟩,⟨(R u49 Z2521 49),Z5776,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3250 127),Z6652,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3563,Z6989,(R u65 Z126 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z4813 u72 72) u90 90),(R Z7630 u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2047,(R Z5354 u102 102),Z2047,Z2047⟩,⟨Z2767,Z5867,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z449 65),Z3742,Z7117,(R u65 Z449 65)⟩,⟨Z1313,Z5063,(R Z7730 u118 118),Z1313⟩,⟨Z2198,Z5472,Z2198,Z2198⟩,⟨Z2966,Z6184,Z2966,Z2966⟩⟩,⟨⟨Z705,Z3886,Z7226,Z705⟩,⟨Z1535,Z5178,Z1535,Z1535⟩,⟨Z2370,(R Z5585 u90 90),Z2370,Z2370⟩,⟨(R Z3121 u108 108),Z6512,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z969,(R Z4590 u102 102),Z7396,Z969⟩,⟨Z1879,Z5274,Z1879,Z1879⟩,⟨(R u49 Z2546 49),(R Z5793 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3291 127),(R (R Z6684 u108 108) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3613,(R (R Z7029 u108 108) u118 118),(R u65 Z226 65)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4836 u72 72),(R Z7662 u108 108),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2083,(R Z5385 u102 102),Z2083,Z2083⟩,⟨(R u127 Z2834 127),Z6060,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z489 76),Z3771,Z7151,(R u76 Z489 76)⟩,⟨(R Z1392 u95 95),Z5085,Z7805,(R Z1392 u95 95)⟩,⟨Z2253,Z5507,Z2253,Z2253⟩,⟨Z3003,(R Z6227 u118 118),Z3003,Z3003⟩⟩,⟨⟨(R u15 Z734 15),Z4122,(R Z7246 u118 118),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5200,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2397,Z5648,Z2397,Z2397⟩,⟨Z3175,Z6588,Z3175,Z3175⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4752 u72 72),Z7471,(R u68 Z1006 68)⟩,⟨Z1926,Z5295,Z1926,Z1926⟩,⟨(R u113 Z2622 113),(R Z5809 u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3328,Z6885,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z272,Z3677,(R Z7048 u108 108),Z272⟩,⟨Z1236,(R (R Z4872 u72 72) u102 102),(R Z7679 u108 108),Z1236⟩,⟨(R Z2130 u97 97),Z5405,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u24 Z2872 24),(R Z6096 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z3829,Z7171,(R u76 (R u68 Z599 68) 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z5110 u90 90),(R Z7826 u108 108),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2319,(R Z5530 u90 90),Z2319,Z2319⟩,⟨(R u127 Z3045 127),Z6292,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4253,(R (R Z7285 u108 108) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1787,Z5219,Z1787,Z1787⟩,⟨Z2467,(R Z5755 u102 102),Z2467,Z2467⟩,⟨Z3222,Z6620,Z3222,Z3222⟩⟩,⟨⟨Z1070,(R Z4778 u72 72),Z7584,Z1070⟩,⟨Z2001,(R Z5313 u90 90),Z2001,Z2001⟩,⟨Z2669,Z5827,Z2669,Z2669⟩,⟨Z3420,Z6908,Z3420,Z3420⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,Z6914,(R u1 Z5 1)⟩,⟨Z1076,(R Z4784 u72 72),Z7599,Z1076⟩,⟨Z2009,Z5319,Z2009,Z2009⟩,⟨Z2678,Z5836,Z2678,Z2678⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),Z3686,Z7061,(R (R Z298 u66 66) u102 102)⟩,⟨(R Z1282 u90 90),(R Z4877 u72 72),Z7684,(R Z1282 u90 90)⟩,⟨Z2136,Z5410,Z2136,Z2136⟩,⟨(R Z2906 u118 118),Z6108,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),Z3842,Z7179,(R u15 Z622 15)⟩,⟨Z1469,Z5117,Z7831,Z1469⟩,⟨Z2342,(R Z5547 u90 90),Z2342,Z2342⟩,⟨(R u127 Z3057 127),Z6336,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z864,Z4301,(R Z7290 u118 118),Z864⟩,⟨Z1798,(R Z5225 u90 90),Z1798,Z1798⟩,⟨Z2479,(R Z5760 u102 102),Z2479,Z2479⟩,⟨(R Z3228 u118 118),Z6631,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,(R Z6969 u118 118),(R u1 Z41 1)⟩,⟨(R u24 Z1092 24),(R Z4801 u72 72),(R Z7616 u118 118),(R u24 Z1092 24)⟩,⟨Z2036,(R Z5339 u90 90),Z2036,Z2036⟩,⟨(R u49 Z2707 49),Z5855,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z375 u4 4),Z3716,(R Z7105 u118 118),(R Z375 u4 4)⟩,⟨Z1300,(R Z4895 u72 72),Z7717,Z1300⟩,⟨(R u98 Z2170 98),Z5436,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u113 Z2940 113),Z6155,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z683,Z3874,(R Z7200 u118 118),Z683⟩,⟨Z1505,(R Z5158 u102 102),Z1505,Z1505⟩,⟨Z2359,(R Z5571 u90 90),Z2359,Z2359⟩,⟨Z3093,Z6452,Z3093,Z3093⟩⟩,⟨⟨Z940,(R Z4410 u90 90),Z7352,Z940⟩,⟨(R u98 Z1847 98),Z5248,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2529 113),Z5781,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3257 127),Z6663,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3575,Z7008,(R u76 (R u68 Z176 68) 76)⟩,⟨(R u24 Z1130 24),(R (R Z4819 u72 72) u90 90),Z7639,(R u24 Z1130 24)⟩,⟨Z2055,Z5374,Z2055,Z2055⟩,⟨Z2775,Z5890,Z2775,Z2775⟩⟩,⟨⟨Z465,Z3756,(R Z7123 u108 108),Z465⟩,⟨Z1363,Z5071,Z7779,Z1363⟩,⟨(R Z2236 u108 108),Z5490,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2980,Z6203,Z2980,Z2980⟩⟩,⟨⟨Z717,(R (R Z3994 u72 72) u90 90),Z7232,Z717⟩,⟨(R Z1551 u90 90),Z5186,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2377,Z5610,Z2377,Z2377⟩,⟨(R u63 Z3127 63),Z6531,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u24 Z975 24),Z4638,(R Z7421 u118 118),(R u24 Z975 24)⟩,⟨Z1894,(R Z5280 u102 102),Z1894,Z1894⟩,⟨(R u113 Z2571 113),(R Z5798 u102 102),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3296 127),(R Z6695 u118 118),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3647,(R Z7034 u118 118),(R u65 Z238 65)⟩,⟨(R u24 Z1188 24),(R Z4847 u72 72),Z7667,(R u24 Z1188 24)⟩,⟨Z2105,Z5391,Z2105,Z2105⟩,⟨(R u127 Z2847 127),Z6075,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z529 15),Z3795,(R Z7156 u118 118),(R u15 Z529 15)⟩,⟨Z1403,(R Z5093 u102 102),(R Z7815 u118 118),Z1403⟩,⟨(R Z2264 u12 12),(R Z5514 u90 90),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R Z3014 u90 90),Z6244,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z750 79),Z4190,Z7269,(R u79 Z750 79)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),Z5205,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5670,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3196,Z6599,Z3196,Z3196⟩⟩,⟨⟨(R Z1018 u88 88),(R Z4765 u72 72),(R Z7482 u108 108),(R Z1018 u88 88)⟩,⟨Z1934,Z5302,Z1934,Z1934⟩,⟨(R u113 Z2634 113),(R Z5814 u102 102),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,Z6894,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3464,Z6920,(R u1 Z9 1)⟩,⟨(R u24 Z1080 24),(R Z4789 u72 72),(R Z7603 u118 118),(R u24 Z1080 24)⟩,⟨Z2019,Z5323,Z2019,Z2019⟩,⟨Z2692,Z5841,Z2692,Z2692⟩⟩,⟨⟨(R u15 Z308 15),Z3692,Z7071,(R u15 Z308 15)⟩,⟨Z1287,(R Z4882 u72 72),Z7698,Z1287⟩,⟨Z2142,Z5415,Z2142,Z2142⟩,⟨(R Z2910 u88 88),Z6120,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z645 79),Z3848,(R Z7183 u108 108),(R u79 Z645 79)⟩,⟨Z1479,(R Z5129 u102 102),Z7841,Z1479⟩,⟨Z2347,(R (R Z5552 u90 90) u102 102),Z2347,Z2347⟩,⟨Z3068,Z6420,Z3068,Z3068⟩⟩,⟨⟨Z887,Z4318,Z7324,Z887⟩,⟨(R Z1814 u97 97),(R Z5230 u90 90),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R Z2505 u80 80) u108 108),Z5767,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨(R u63 Z3237 63),Z6639,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3536,(R Z6977 u108 108),(R u1 Z103 1)⟩,⟨Z1096,(R Z4806 u72 72),Z7620,Z1096⟩,⟨Z2040,Z5344,Z2040,Z2040⟩,⟨(R u113 Z2739 113),Z5859,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3726,Z7110,(R u1 Z426 1)⟩,⟨Z1304,(R Z4902 u72 72),(R Z7723 u108 108),Z1304⟩,⟨(R u98 Z2180 98),Z5447,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u113 Z2952 113),(R Z6163 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z691,Z3879,Z7219,Z691⟩,⟨Z1510,(R Z5162 u102 102),Z1510,Z1510⟩,⟨Z2363,(R Z5577 u90 90),Z2363,Z2363⟩,⟨Z3097,(R Z6476 u108 108),Z3097,Z3097⟩⟩,⟨⟨Z950,Z4462,Z7380,Z950⟩,⟨(R u98 Z1856 98),Z5255,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u113 Z2534 113),Z5786,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3264,Z6671,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3585,(R Z7017 u108 108),(R u1 Z195 1)⟩,⟨Z1167,(R (R Z4823 u72 72) u90 90),Z7653,Z1167⟩,⟨Z2073,Z5378,Z2073,Z2073⟩,⟨Z2779,Z6032,Z2779,Z2779⟩⟩,⟨⟨(R Z480 u12 12),Z3761,Z7127,(R Z480 u12 12)⟩,⟨Z1370,Z5075,(R Z7794 u118 118),Z1370⟩,⟨Z2241,Z5496,Z2241,Z2241⟩,⟨Z2988,Z6211,Z2988,Z2988⟩⟩,⟨⟨(R Z721 u80 80),(R Z4010 u72 72),(R Z7236 u118 118),(R Z721 u80 80)⟩,⟨(R u96 Z1645 96),Z5191,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2384,(R Z5617 u102 102),Z2384,Z2384⟩,⟨(R u127 Z3153 127),Z6575,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u24 Z983 24),Z4678,(R Z7432 u118 118),(R u24 Z983 24)⟩,⟨Z1912,(R Z5284 u102 102),Z1912,Z1912⟩,⟨Z2594,(R Z5802 u102 102),Z2594,Z2594⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z6703 u118 118),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨Z258,Z3658,Z7038,Z258⟩,⟨(R u24 Z1195 24),(R Z4864 u72 72),(R Z7671 u118 118),(R u24 Z1195 24)⟩,⟨Z2110,Z5397,Z2110,Z2110⟩,⟨Z2855,(R Z6083 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3810,(R Z7163 u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u96 Z1425 96),Z5100,Z7819,(R u96 Z1425 96)⟩,⟨Z2295,(R Z5519 u90 90),Z2295,Z2295⟩,⟨Z3018,Z6268,Z3018,Z3018⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u95 95),(R Z4198 u90 90),Z7275,(R (R (R u79 Z757 79) u80 80) u95 95)⟩,⟨Z1770,Z5209,Z1770,Z1770⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5677 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3200,Z6607,Z3200,Z3200⟩⟩,⟨⟨Z1032,(R (R Z4770 u72 72) u90 90),(R Z7488 u118 118),Z1032⟩,⟨Z1944,Z5306,Z1944,Z1944⟩,⟨Z2652,Z5819,Z2652,Z2652⟩,⟨Z3395,(R Z6899 u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,Z6933,(R u65 Z24 65)⟩,⟨Z1084,(R Z4793 u72 72),(R Z7607 u108 108),Z1084⟩,⟨Z2028,(R Z5327 u90 90),Z2028,Z2028⟩,⟨Z2696,Z5847,Z2696,Z2696⟩⟩,⟨⟨(R u79 Z340 79),Z3699,Z7096,(R u79 Z340 79)⟩,⟨Z1292,(R Z4887 u72 72),Z7704,Z1292⟩,⟨Z2149,(R Z5421 u90 90),Z2149,Z2149⟩,⟨(R u49 Z2917 49),Z6139,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z656 79),Z3859,Z7187,(R u79 Z656 79)⟩,⟨Z1483,Z5150,(R (R Z7846 u108 108) u118 118),Z1483⟩,⟨Z2351,(R (R Z5557 u90 90) u102 102),Z2351,Z2351⟩,⟨Z3083,Z6435,Z3083,Z3083⟩⟩,⟨⟨(R Z913 u66 66),Z4350,Z7332,(R Z913 u66 66)⟩,⟨Z1823,(R Z5234 u90 90),Z1823,Z1823⟩,⟨(R u49 Z2514 49),Z5773,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),(R Z6647 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3551,Z6981,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,(R Z4810 u72 72),(R Z7626 u108 108),Z1119⟩,⟨Z2044,Z5350,Z2044,Z2044⟩,⟨Z2755,Z5864,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z441 65),Z3735,Z7114,(R u65 Z441 65)⟩,⟨Z1308,(R Z5059 u90 90),Z7727,Z1308⟩,⟨Z2189,Z5453,Z2189,Z2189⟩,⟨(R u113 Z2958 113),Z6172,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z696,Z3883,Z7223,Z696⟩,⟨(R u96 Z1528 96),Z5174,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2367,(R Z5582 u90 90),Z2367,Z2367⟩,⟨(R Z3118 u108 108),Z6500,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z965,Z4574,(R Z7391 u108 108),Z965⟩,⟨Z1871,Z5269,Z1871,Z1871⟩,⟨(R u49 Z2542 49),(R Z5790 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),(R Z6679 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3593,Z7021,(R u1 Z213 1)⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4829 u72 72) u102 102),Z7659,(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5382 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u63 Z2814 63),Z6044,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z484,Z3765,Z7144,Z484⟩,⟨(R Z1388 u95 95),Z5082,Z7800,(R Z1388 u95 95)⟩,⟨Z2247,Z5504,Z2247,Z2247⟩,⟨Z2992,Z6219,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z729 15),(R Z4038 u72 72),(R Z7243 u108 108),(R u15 Z729 15)⟩,⟨(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),Z5196,(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1656 u80 80) u88 88) u95 95) 96)⟩,⟨Z2393,Z5635,Z2393,Z2393⟩,⟨(R u127 Z3164 127),(R Z6583 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u68 Z999 68),Z4726,(R Z7442 u118 118),(R u68 Z999 68)⟩,⟨(R (R Z1920 u97 97) u102 102),Z5290,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2598 49),(R Z5806 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3322,(R Z6711 u118 118),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z267,Z3666,Z7044,Z267⟩,⟨(R u24 Z1205 24),(R (R Z4868 u72 72) u102 102),(R Z7676 u118 118),(R u24 Z1205 24)⟩,⟨Z2116,Z5402,Z2116,Z2116⟩,⟨(R u24 Z2866 24),Z6089,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u79 Z557 79),Z3817,(R Z7168 u118 118),(R u79 Z557 79)⟩,⟨(R u76 Z1430 76),(R Z5105 u90 90),(R Z7823 u108 108),(R u76 Z1430 76)⟩,⟨Z2304,(R Z5525 u90 90),Z2304,Z2304⟩,⟨(R u63 Z3025 63),Z6283,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4242,Z7282,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1783,Z5214,Z1783,Z1783⟩,⟨Z2454,Z5703,Z2454,Z2454⟩,⟨Z3210,Z6615,Z3210,Z3210⟩⟩,⟨⟨Z1052,(R (R Z4775 u72 72) u102 102),(R Z7576 u118 118),Z1052⟩,⟨Z1978,Z5310,Z1978,Z1978⟩,⟨Z2666,Z5824,Z2666,Z2666⟩,⟨Z3415,Z6904,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,(R Z6944 u118 118),(R u65 Z29 65)⟩,⟨(R u24 Z1088 24),(R Z4797 u72 72),Z7612,(R u24 Z1088 24)⟩,⟨Z2032,(R Z5333 u90 90),Z2032,Z2032⟩,⟨Z2700,Z5851,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z346 79),Z3706,Z7101,(R u79 Z346 79)⟩,⟨Z1296,(R Z4891 u72 72),(R Z7713 u108 108),Z1296⟩,⟨(R Z2162 u34 34),(R Z5428 u90 90),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u49 Z2927 49),Z6147,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z660 79),Z3863,Z7195,(R u79 Z660 79)⟩,⟨(R Z1496 u95 95),Z5154,(R Z7851 u118 118),(R Z1496 u95 95)⟩,⟨Z2355,(R Z5564 u90 90),Z2355,Z2355⟩,⟨Z3088,(R Z6444 u118 118),Z3088,Z3088⟩⟩,⟨⟨Z922,Z4366,Z7339,Z922⟩,⟨(R (R Z1840 u4 4) u34 34),Z5241,(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R u49 Z2524 49),Z5777,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3251 127),(R Z6655 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R Z6990 u118 118),(R u65 Z127 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z4814 u72 72) u90 90),Z7631,(R (R Z1126 u88 88) u118 118)⟩,⟨Z2048,Z5359,Z2048,Z2048⟩,⟨Z2768,Z5868,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z450 65),Z3745,Z7119,(R u65 Z450 65)⟩,⟨Z1314,(R Z5064 u102 102),Z7731,Z1314⟩,⟨Z2204,(R Z5477 u102 102),Z2204,Z2204⟩,⟨Z2969,Z6188,Z2969,Z2969⟩⟩,⟨⟨Z706,Z3915,Z7227,Z706⟩,⟨(R u96 Z1540 96),Z5179,(R u96 Z1540 96),(R u96 Z1540 96)⟩,⟨Z2371,(R Z5586 u90 90),Z2371,Z2371⟩,⟨(R Z3122 u108 108),(R Z6515 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z970,(R Z4606 u102 102),(R Z7397 u118 118),Z970⟩,⟨Z1880,Z5275,Z1880,Z1880⟩,⟨(R u49 Z2548 49),(R Z5794 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3292 127),(R Z6687 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3620,(R Z7030 u108 108),(R u65 Z227 65)⟩,⟨(R Z1181 u95 95),(R Z4839 u72 72),Z7663,(R Z1181 u95 95)⟩,⟨Z2084,(R Z5386 u102 102),Z2084,Z2084⟩,⟨(R u127 Z2837 127),Z6067,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u76 Z498 76),Z3773,Z7152,(R u76 Z498 76)⟩,⟨(R Z1393 u95 95),Z5086,(R Z7808 u108 108),(R Z1393 u95 95)⟩,⟨Z2254,Z5508,Z2254,Z2254⟩,⟨Z3005,(R Z6228 u118 118),Z3005,Z3005⟩⟩,⟨⟨(R u15 Z737 15),Z4130,Z7247,(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5201,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2398 u102 102),Z5650,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3177,Z6591,Z3177,Z3177⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4753 u72 72),(R Z7472 u118 118),(R u68 Z1010 68)⟩,⟨Z1927,Z5296,Z1927,Z1927⟩,⟨(R u113 Z2623 113),(R Z5810 u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3345,Z6888,Z3345,Z3345⟩⟩⟩,⟨⟨⟨Z281,Z3680,Z7050,Z281⟩,⟨Z1259,(R (R Z4873 u72 72) u102 102),(R (R Z7680 u108 108) u118 118),Z1259⟩,⟨(R Z2131 u97 97),Z5406,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u24 Z2875 24),Z6099,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z3830,(R Z7172 u118 118),(R u76 (R u68 Z605 68) 76)⟩,⟨(R u76 Z1440 76),(R Z5111 u90 90),Z7827,(R u76 Z1440 76)⟩,⟨Z2326,(R Z5531 u90 90),Z2326,Z2326⟩,⟨(R u127 Z3049 127),Z6316,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4254,(R Z7286 u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1788,Z5220,Z1788,Z1788⟩,⟨Z2475,(R Z5756 u102 102),Z2475,Z2475⟩,⟨(R Z3224 u118 118),(R Z6623 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z1071,(R Z4780 u72 72),Z7585,Z1071⟩,⟨Z2002,Z5314,Z2002,Z2002⟩,⟨Z2670,Z5828,Z2670,Z2670⟩,⟨Z3451,Z6910,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R Z6915 u118 118),(R u1 Z6 1)⟩,⟨(R u24 Z1077 24),(R (R Z4785 u72 72) u90 90),(R Z7600 u108 108),(R u24 Z1077 24)⟩,⟨Z2010,Z5320,Z2010,Z2010⟩,⟨Z2685,Z5837,Z2685,Z2685⟩⟩,⟨⟨(R (R (R Z299 u66 66) u72 72) u102 102),Z3689,Z7065,(R (R (R Z299 u66 66) u72 72) u102 102)⟩,⟨(R Z1283 u90 90),(R Z4879 u72 72),(R Z7685 u118 118),(R Z1283 u90 90)⟩,⟨Z2137,Z5412,Z2137,Z2137⟩,⟨(R (R Z2907 u88 88) u118 118),Z6111,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z630 15),Z3843,Z7180,(R u15 Z630 15)⟩,⟨Z1470,(R Z5118 u102 102),(R Z7832 u118 118),Z1470⟩,⟨Z2343,(R Z5548 u90 90),Z2343,Z2343⟩,⟨(R u127 Z3061 127),(R Z6344 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z875,Z4302,Z7291,Z875⟩,⟨Z1808,(R (R Z5226 u90 90) u102 102),Z1808,Z1808⟩,⟨(R (R Z2502 u80 80) u108 108),Z5762,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨(R Z3229 u118 118),Z6632,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,Z6970,(R u1 Z43 1)⟩,⟨Z1093,(R Z4803 u72 72),Z7617,Z1093⟩,⟨Z2037,Z5340,Z2037,Z2037⟩,⟨(R u49 Z2717 49),Z5856,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z406,Z3719,Z7106,Z406⟩,⟨Z1301,(R Z4898 u72 72),(R Z7718 u108 108),Z1301⟩,⟨(R u98 Z2171 98),Z5440,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u113 Z2943 113),Z6156,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z688,Z3875,Z7215,Z688⟩,⟨Z1506,(R Z5159 u102 102),Z1506,Z1506⟩,⟨Z2360,(R Z5573 u90 90),Z2360,Z2360⟩,⟨Z3094,Z6460,Z3094,Z3094⟩⟩,⟨⟨Z941,(R Z4411 u90 90),Z7367,Z941⟩,⟨(R u98 (R u68 Z1848 68) 98),(R Z5249 u102 102),(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,⟨(R u113 Z2530 113),Z5783,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3258 127),Z6664,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3577,(R Z7011 u108 108),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u24 Z1133 24),(R (R Z4820 u72 72) u90 90),Z7640,(R u24 Z1133 24)⟩,⟨Z2061,Z5375,Z2061,Z2061⟩,⟨Z2776,Z5918,Z2776,Z2776⟩⟩,⟨⟨Z466,Z3758,Z7124,Z466⟩,⟨Z1364,Z5072,(R Z7780 u118 118),Z1364⟩,⟨(R Z2237 u108 108),Z5491,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2981,Z6204,Z2981,Z2981⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z3995 u72 72) u90 90),(R Z7233 u108 108),(R Z718 u80 80)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5188,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2378,Z5613,Z2378,Z2378⟩,⟨(R u63 Z3128 63),Z6532,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u24 Z977 24),Z4658,Z7422,(R u24 Z977 24)⟩,⟨Z1896,(R Z5281 u102 102),Z1896,Z1896⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z5799 u102 102),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R Z6696 u118 118),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3649,Z7035,(R u65 Z239 65)⟩,⟨(R u24 Z1189 24),(R (R Z4859 u72 72) u102 102),(R Z7668 u108 108),(R u24 Z1189 24)⟩,⟨Z2107,Z5393,Z2107,Z2107⟩,⟨(R u127 Z2849 127),Z6076,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3797,Z7157,(R u15 Z531 15)⟩,⟨Z1409,Z5095,Z7816,Z1409⟩,⟨(R Z2265 u12 12),(R Z5515 u90 90),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R Z3015 u90 90),Z6248,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z751 79),Z4191,Z7272,(R u79 Z751 79)⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z5206,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5671,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3197,Z6600,Z3197,Z3197⟩⟩,⟨⟨Z1023,(R Z4766 u72 72),Z7483,Z1023⟩,⟨Z1938,Z5303,Z1938,Z1938⟩,⟨(R u113 Z2635 113),(R Z5815 u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3380,Z6895,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,Z6925,(R u1 Z12 1)⟩,⟨Z1081,(R (R Z4790 u72 72) u102 102),Z7604,Z1081⟩,⟨Z2024,Z5324,Z2024,Z2024⟩,⟨Z2693,Z5843,Z2693,Z2693⟩⟩,⟨⟨(R u15 Z309 15),Z3694,(R Z7080 u118 118),(R u15 Z309 15)⟩,⟨Z1289,(R Z4883 u72 72),Z7701,Z1289⟩,⟨Z2143,Z5416,Z2143,Z2143⟩,⟨(R (R Z2911 u88 88) u118 118),Z6128,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z646 79),Z3849,Z7184,(R u79 Z646 79)⟩,⟨Z1480,Z5135,(R Z7843 u108 108),Z1480⟩,⟨Z2348,(R (R Z5554 u90 90) u102 102),Z2348,Z2348⟩,⟨Z3071,Z6423,Z3071,Z3071⟩⟩,⟨⟨Z888,Z4322,Z7329,Z888⟩,⟨(R Z1815 u97 97),(R Z5231 u90 90),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2509 49),Z5768,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3238 63),Z6640,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,Z6978,(R u1 Z104 1)⟩,⟨Z1107,(R Z4807 u72 72),Z7622,Z1107⟩,⟨Z2041,Z5347,Z2041,Z2041⟩,⟨(R u113 Z2743 113),Z5860,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3729,Z7111,(R u65 Z434 65)⟩,⟨Z1305,(R Z4903 u72 72),(R Z7724 u108 108),Z1305⟩,⟨Z2181,Z5450,Z2181,Z2181⟩,⟨(R u113 Z2953 113),(R Z6164 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z692,Z3880,Z7220,Z692⟩,⟨Z1517,(R Z5163 u102 102),Z1517,Z1517⟩,⟨Z2364,(R Z5578 u90 90),Z2364,Z2364⟩,⟨Z3101,Z6483,Z3101,Z3101⟩⟩,⟨⟨Z952,Z4502,Z7382,Z952⟩,⟨(R u98 (R u68 Z1857 68) 98),Z5256,(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,⟨(R u113 Z2538 113),Z5787,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3265 63),Z6672,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3587,Z7018,(R u1 Z200 1)⟩,⟨Z1168,(R (R Z4824 u72 72) u90 90),Z7654,Z1168⟩,⟨(R Z2077 u102 102),Z5379,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2806,Z6035,Z2806,Z2806⟩⟩,⟨⟨(R Z481 u12 12),Z3762,Z7138,(R Z481 u12 12)⟩,⟨Z1371,Z5076,(R Z7796 u118 118),Z1371⟩,⟨Z2243,Z5500,Z2243,Z2243⟩,⟨Z2989,Z6212,Z2989,Z2989⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z4014 u72 72) u102 102),Z7237,(R Z723 u80 80)⟩,⟨(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),Z5193,(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1653 u80 80) u88 88) u95 95) 96)⟩,⟨Z2386,(R Z5621 u102 102),Z2386,Z2386⟩,⟨(R u127 Z3154 127),Z6576,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z985,Z4694,Z7433,Z985⟩,⟨Z1917,Z5286,Z1917,Z1917⟩,⟨(R u49 Z2595 49),(R Z5803 u102 102),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,(R Z6704 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z261,Z3661,Z7040,Z261⟩,⟨(R u24 Z1198 24),(R Z4865 u72 72),Z7672,(R u24 Z1198 24)⟩,⟨Z2112,Z5399,Z2112,Z2112⟩,⟨Z2859,(R Z6084 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3811,(R Z7164 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5101,Z7820,(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2300,(R Z5520 u90 90),Z2300,Z2300⟩,⟨(R u63 Z3019 63),Z6272,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4199 u90 90),(R Z7276 u118 118),(R u15 Z760 15)⟩,⟨Z1771,Z5210,Z1771,Z1771⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5678 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3201,Z6608,Z3201,Z3201⟩⟩,⟨⟨Z1046,(R Z4771 u72 72),Z7567,Z1046⟩,⟨(R Z1945 u34 34),Z5307,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2658,Z5820,Z2658,Z2658⟩,⟨Z3397,Z6900,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,Z6935,(R u65 Z25 65)⟩,⟨Z1085,(R Z4794 u72 72),Z7608,Z1085⟩,⟨Z2029,(R Z5328 u90 90),Z2029,Z2029⟩,⟨Z2697,Z5848,Z2697,Z2697⟩⟩,⟨⟨(R u79 Z341 79),Z3701,Z7098,(R u79 Z341 79)⟩,⟨Z1293,(R Z4888 u72 72),Z7709,Z1293⟩,⟨Z2152,(R (R Z5422 u90 90) u102 102),Z2152,Z2152⟩,⟨(R u49 Z2920 49),Z6140,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z657 79),Z3860,Z7189,(R u79 Z657 79)⟩,⟨Z1490,Z5151,(R Z7847 u108 108),Z1490⟩,⟨Z2352,(R (R Z5558 u90 90) u102 102),Z2352,Z2352⟩,⟨Z3085,Z6436,Z3085,Z3085⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),Z4354,Z7334,(R (R Z914 u66 66) u90 90)⟩,⟨Z1824,Z5235,Z1824,Z1824⟩,⟨(R u49 Z2515 49),Z5774,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R Z6648 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3553,Z6985,(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1123 u88 88),(R Z4811 u72 72),Z7627,(R Z1123 u88 88)⟩,⟨Z2045,Z5351,Z2045,Z2045⟩,⟨Z2761,Z5865,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z446 65),Z3739,Z7115,(R u65 Z446 65)⟩,⟨Z1310,Z5060,(R Z7728 u118 118),Z1310⟩,⟨Z2191,Z5469,Z2191,Z2191⟩,⟨Z2961,Z6175,Z2961,Z2961⟩⟩,⟨⟨Z697,Z3884,Z7224,Z697⟩,⟨(R u96 Z1529 96),Z5175,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨Z2368,(R Z5583 u90 90),Z2368,Z2368⟩,⟨Z3119,Z6504,Z3119,Z3119⟩⟩,⟨⟨Z966,Z4577,Z7392,Z966⟩,⟨Z1873,Z5271,Z1873,Z1873⟩,⟨(R u49 Z2543 49),(R Z5791 u102 102),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),(R Z6680 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3595,Z7024,(R u65 Z221 65)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4831 u72 72),Z7660,(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2081 u72 72),(R Z5383 u102 102),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u63 Z2824 63),Z6052,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z485 u12 12),Z3767,Z7145,(R Z485 u12 12)⟩,⟨(R Z1389 u95 95),Z5083,(R Z7801 u118 118),(R Z1389 u95 95)⟩,⟨Z2248,Z5505,Z2248,Z2248⟩,⟨Z2994,Z6220,Z2994,Z2994⟩⟩,⟨⟨(R u15 Z731 15),(R Z4042 u72 72),Z7244,(R u15 Z731 15)⟩,⟨(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),Z5198,(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96),(R u96 (R (R (R Z1657 u80 80) u88 88) u95 95) 96)⟩,⟨(R Z2395 u102 102),Z5636,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3165 127),(R Z6584 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u68 Z1004 68),Z4730,Z7465,(R u68 Z1004 68)⟩,⟨(R (R Z1922 u97 97) u102 102),Z5292,(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2610 49),(R Z5807 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,(R Z6712 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z268,Z3670,Z7046,Z268⟩,⟨(R (R u24 Z1208 24) u32 32),(R (R Z4870 u72 72) u102 102),Z7677,(R (R u24 Z1208 24) u32 32)⟩,⟨Z2121,Z5403,Z2121,Z2121⟩,⟨Z2870,Z6091,Z2870,Z2870⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z3823,Z7169,(R u76 (R u68 Z593 68) 76)⟩,⟨(R u96 (R u76 Z1437 76) 96),(R (R Z5106 u90 90) u102 102),(R Z7824 u108 108),(R u96 (R u76 Z1437 76) 96)⟩,⟨Z2313,(R Z5528 u90 90),Z2313,Z2313⟩,⟨(R u63 Z3036 63),Z6284,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4246,(R Z7283 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1785,Z5215,Z1785,Z1785⟩,⟨Z2465,Z5705,Z2465,Z2465⟩,⟨Z3215,Z6616,Z3215,Z3215⟩⟩,⟨⟨Z1057,(R Z4776 u72 72),Z7577,Z1057⟩,⟨Z1989,Z5311,Z1989,Z1989⟩,⟨Z2667,Z5825,Z2667,Z2667⟩,⟨Z3417,Z6905,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,Z6964,(R u65 Z31 65)⟩,⟨(R u24 Z1089 24),(R Z4798 u72 72),(R Z7613 u108 108),(R u24 Z1089 24)⟩,⟨Z2033,(R Z5336 u90 90),Z2033,Z2033⟩,⟨(R u49 Z2701 49),Z5852,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3708,(R Z7102 u108 108),(R Z349 u72 72)⟩,⟨Z1297,(R Z4892 u72 72),Z7714,Z1297⟩,⟨(R u98 Z2167 98),(R Z5429 u90 90),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u49 Z2929 49),Z6148,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z669,Z3866,(R Z7197 u108 108),Z669⟩,⟨(R Z1497 u95 95),Z5155,(R Z7852 u118 118),(R Z1497 u95 95)⟩,⟨Z2356,(R Z5566 u90 90),Z2356,Z2356⟩,⟨Z3089,Z6445,Z3089,Z3089⟩⟩,⟨⟨Z925,(R Z4371 u90 90),Z7340,Z925⟩,⟨(R Z1843 u4 4),Z5243,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2525 113),Z5778,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3253 127),(R Z6656 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,Z6991,(R u65 Z128 65)⟩,⟨(R Z1127 u118 118),(R (R Z4816 u72 72) u90 90),(R Z7632 u118 118),(R Z1127 u118 118)⟩,⟨Z2049,Z5360,Z2049,Z2049⟩,⟨Z2769,Z5869,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z452 65),Z3746,Z7120,(R u65 Z452 65)⟩,⟨Z1341,Z5068,(R Z7732 u118 118),Z1341⟩,⟨Z2212,(R Z5478 u102 102),Z2212,Z2212⟩,⟨Z2976,Z6192,Z2976,Z2976⟩⟩,⟨⟨Z714,(R Z3982 u72 72),Z7229,Z714⟩,⟨(R u96 Z1541 96),Z5180,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2372,Z5588,Z2372,Z2372⟩,⟨(R Z3123 u108 108),(R Z6516 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u24 Z971 24),(R Z4610 u102 102),Z7411,(R u24 Z971 24)⟩,⟨Z1885,Z5276,Z1885,Z1885⟩,⟨(R u49 Z2550 49),(R Z5795 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3293 127),(R Z6688 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3642,Z7031,(R u65 Z232 65)⟩,⟨(R u24 Z1183 24),(R (R Z4840 u72 72) u102 102),Z7664,(R u24 Z1183 24)⟩,⟨Z2095,(R Z5387 u102 102),Z2095,Z2095⟩,⟨(R u127 Z2840 127),Z6068,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),Z3774,(R Z7153 u108 108),(R (R Z510 u66 66) u90 90)⟩,⟨Z1394,Z5087,(R Z7809 u108 108),Z1394⟩,⟨Z2256,(R Z5509 u90 90),Z2256,Z2256⟩,⟨Z3008,Z6231,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z741 15),Z4175,Z7262,(R u15 Z741 15)⟩,⟨(R u98 Z1752 98),Z5202,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2399 u102 102),Z5665,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3182,Z6592,Z3182,Z3182⟩⟩,⟨⟨Z1011,(R (R Z4754 u72 72) u90 90),Z7473,Z1011⟩,⟨Z1928,Z5299,Z1928,Z1928⟩,⟨(R u113 Z2624 113),(R Z5811 u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3372,Z6889,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z3682,(R Z7051 u118 118),(R (R Z294 u66 66) u72 72)⟩,⟨Z1260,(R (R Z4874 u72 72) u102 102),(R Z7681 u108 108),Z1260⟩,⟨(R Z2133 u97 97),Z5407,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u24 Z2878 24),Z6100,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z3831,Z7175,(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1447,(R Z5112 u90 90),(R Z7828 u118 118),Z1447⟩,⟨Z2330,(R Z5543 u90 90),Z2330,Z2330⟩,⟨(R u127 Z3050 127),Z6320,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4255,Z7287,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1789,Z5221,Z1789,Z1789⟩,⟨Z2476,(R Z5757 u102 102),Z2476,Z2476⟩,⟨(R Z3225 u118 118),(R Z6624 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z1072,(R Z4781 u72 72),(R Z7586 u118 118),Z1072⟩,⟨Z2004,Z5315,Z2004,Z2004⟩,⟨Z2671,Z5832,Z2671,Z2671⟩,⟨Z3452,Z6911,Z3452,Z3452⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34188 ok34188)
