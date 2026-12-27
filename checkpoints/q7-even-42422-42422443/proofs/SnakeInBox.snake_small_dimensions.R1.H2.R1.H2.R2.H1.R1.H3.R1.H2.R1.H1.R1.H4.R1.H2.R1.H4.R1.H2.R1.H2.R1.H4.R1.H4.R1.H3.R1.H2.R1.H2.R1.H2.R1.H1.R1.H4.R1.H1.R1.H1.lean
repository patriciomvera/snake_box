import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s33975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 97867675353126) (lf 57349)) (node (lf 15944730714125) (lf 954870333855924252) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369674949) (lf 819740897712603164) (lf 15369674949) (lf 15369674949)) (node (lf 7315693605) (lf 1004411578487455764) (lf 7315693605) (lf 7315693605))) (node (node (lf 22541129293829) (lf 3227955) (lf 114362765934666) (lf 22541129293829)) (node (lf 8265006124671490523280) (lf 1080971124630487086) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8781650092016033906830) (lf 13825065000) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1639378441600868458) (lf 14094426194) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 5301723143) (lf 3539291) (lf 5301723143) (lf 5301723143)) (node (lf 61026049777679) (lf 963883580894396494) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704738771141) (lf 138550143057966) (lf 134704738771141) (lf 134704738771141)) (node (lf 7718199347) (lf 1062977062656868447) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108257235077) (lf 119859854393379) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001394393259) (lf 11543904272) (lf 138001394393259) (lf 138001394393259)) (node (lf 14698586269) (lf 16912449656) (lf 14698586269) (lf 14698586269)) (node (lf 68727732084845) (lf 93468420816916) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1335431) (lf 3326221) (lf 7748515307749944885286) (lf 1335431)) (node (lf 10537312397) (lf 102265520603176) (lf 10537312397) (lf 10537312397)) (node (lf 8486466157489704943750) (lf 8264961085922410414108) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798663) (lf 122608834625572) (lf 7986798663) (lf 7986798663))) (node (node (lf 1138699) (lf 3375425) (lf 134154915053656) (lf 1138699)) (node (lf 56628540153895) (lf 1080971125167358006) (lf 56628540153895) (lf 56628540153895)) (node (lf 16175079633) (lf 1135030259721961512) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368016167084) (lf 1004418177570586674) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10035389081661512728588) (lf 3195245) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11289668611578869858322) (lf 1008922877850550356) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 119311441748167) (lf 113262180548666) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936103172250681444) (lf 936823494652755976) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14429659287) (lf 927848735286345744) (lf 14429659287) (lf 14429659287)) (node (lf 12953559227) (lf 8265096187314162008080) (lf 12953559227) (lf 12953559227)) (node (lf 778327) (lf 9298240000213807661152) (lf 778327) (lf 778327)) (node (lf 17249050813) (lf 7748515297854340235284) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 127554758180906) (lf 2483200005)) (node (lf 1826977) (lf 138549404860456) (lf 1826977) (lf 1826977)) (node (lf 15906463941) (lf 8265105201110486532124) (lf 15906463941) (lf 15906463941)) (node (lf 66527500754985) (lf 1004410480183771174) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624500363) (lf 3260743) (lf 7969930296323065118788) (lf 13624500363)) (node (lf 1333122667058085924) (lf 1080971125435793466) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 120410819158163) (lf 954868685662224448) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040911023) (lf 1099000917779185732) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (node (lf 1548437) (lf 1080983770423492698) (lf 1548437) (lf 1548437)) (node (lf 66526426882073) (lf 8855392024062220468288) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798647) (lf 9002893888271801679880) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280507029) (lf 94568939978776) (lf 119307280507029) (lf 119307280507029)) (node (lf 9298023808194401632412) (lf 837764098891923480) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345441489) (lf 14966390792) (lf 141302345441489) (lf 141302345441489)) (node (lf 2105591) (lf 909818389160312868) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764852231) (lf 3227943) (lf 118759872987196) (lf 4764852231)) (node (lf 2214797329) (lf 119859855065178) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 11677319208) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 12819251250) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731940485) (lf 3162451) (lf 9002947967751213940810) (lf 9731940485)) (node (lf 8633913990596238000266) (lf 14227767331) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933972254741) (lf 1008923975818674262) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419347177) (lf 1004418179583852624) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (node (lf 100617327796375) (lf 7084234350616960499728) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694859) (lf 14228062292) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710125199448) (lf 118756651761676) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 6107144219) (lf 1080971123154092056) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231151776) (lf 9298023787849274884120) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892547) (lf 14966423564) (lf 1892547) (lf 1892547)) (node (lf 8658067553) (lf 972880879511109668) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 548869) (lf 3285391) (lf 111061815083046) (lf 548869)) (node (lf 10478020867438799962124) (lf 981891931620196380) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1630279) (lf 954848888546983964) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1062930883168428052) (lf 15906709733) (lf 15906709733))) (node (node (lf 9740061023700435124228) (lf 3359031) (lf 134153975529546) (lf 9740061023700435124228)) (node (lf 352291) (lf 864791194952532022) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 15033172008) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177963) (lf 15570821224) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745239183) (lf 3440993) (lf 11745239183) (lf 11745239183)) (node (lf 11142328850567594819598) (lf 1008919577168183374) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14295802005) (lf 105565330604086) (lf 14295802005) (lf 14295802005)) (node (lf 16443662515) (lf 76974940848136) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408773) (lf 89619861667856) (lf 14295408773) (lf 14295408773)) (node (lf 7010609527555859234970) (lf 105562780467216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980386005) (lf 8265105231896812109908) (lf 16980386005) (lf 16980386005)) (node (lf 14020102025499227619436) (lf 108861583835156) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1597579) (lf 3522833) (lf 7748542329347709157414) (lf 1597579)) (node (lf 270359) (lf 1335336) (lf 270359) (lf 270359)) (node (lf 12175328519692063694914) (lf 105563585773596) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577798375) (lf 122609505796132) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3506497) (lf 7748515314347014651954) (lf 2885804043)) (node (lf 88859811120682653817520134) (lf 864793393975787578) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1080987069898670224) (lf 864786797510000686) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7449960527) (lf 909830485197799484) (lf 7449960527) (lf 7449960527))) (node (node (lf 88520417976457) (lf 3285391) (lf 88520417976457) (lf 88520417976457)) (node (lf 12282388627) (lf 116561319755860) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 138550948364346) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724936103172250566740) (lf 93467615510536) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14429642887) (lf 963877532305375248) (lf 14429642887) (lf 14429642887)) (node (lf 12685107357) (lf 702645107438092312) (lf 12685107357) (lf 12685107357)) (node (lf 1827031) (lf 122606687084582) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131196) (lf 7748524305053594992660) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 103366038880306) (lf 10000343173)) (node (lf 1826971) (lf 102266125443130) (lf 1826971) (lf 1826971)) (node (lf 15906463885) (lf 95669054717992) (lf 15906463885) (lf 15906463885)) (node (lf 66528037642281) (lf 1004418176765280294) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15944059559941) (lf 3293515) (lf 8560235113882099269700) (lf 15944059559941)) (node (lf 58827831894059) (lf 12886237248) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043744303020015894674) (lf 1135012670757371968) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856946281) (lf 1004421477447696454) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1080987066810892384) (lf 1499191) (lf 1499191)) (node (lf 66526963769369) (lf 1135012667536113728) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577781975) (lf 666609713080860684) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 837759151089598488) (lf 10805780629) (lf 10805780629)) (node (lf 516143) (lf 963864888458526744) (lf 516143) (lf 516143)) (node (lf 942181) (lf 1004411577682149384) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 11945787428) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 108864805060676) (lf 9597689991)) (node (lf 6509830161) (lf 131954482970736) (lf 6509830161) (lf 6509830161)) (node (lf 61028197556295) (lf 963870381587218472) (lf 61028197556295) (lf 61028197556295)) (node (lf 7181262891) (lf 13154902084) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293049477) (lf 3342675) (lf 8707836094666878156880) (lf 95118293049477)) (node (lf 130303739125901) (lf 15033720928) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 123156846018656) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011731837160) (lf 1098992666072973375) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953510041) (lf 7084252365015470014480) (lf 12953510041) (lf 12953510041)) (node (lf 12765696389844702937114) (lf 131955757547606) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8255332443) (lf 7969840193544191967244) (lf 8255332443) (lf 8255332443))) (node (node (lf 6107389979) (lf 89620666974236) (lf 6107389979) (lf 6107389979)) (node (lf 614467) (lf 119856968712216) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1004411577950584844) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 1062957271447273508) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 127554489745446) (lf 77978150488493595035746308)) (node (lf 10537361549) (lf 1080971123422527516) (lf 10537361549) (lf 10537361549)) (node (lf 12027736546106338197510) (lf 1134992876326158364) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 122606955348004) (lf 15906676933) (lf 15906676933))) (node (node (lf 84122371432583) (lf 3359035) (lf 129756331606096) (lf 84122371432583)) (node (lf 1466531) (lf 954863187500105782) (lf 1466531) (lf 1466531)) (node (lf 1513271052884099088) (lf 1008922871206674472) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175177957) (lf 15839518828) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745222791) (lf 3539297) (lf 11745222791) (lf 11745222791)) (node (lf 131403384938639) (lf 113262784872526) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 123157516910646) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 666607514057605128) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 819744752043212816) (lf 1677910023) (lf 1677910023)) (node (lf 9224227823600260169882) (lf 116557896908816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980385949) (lf 1080980466855444564) (lf 16980385949) (lf 16980385949)) (node (lf 16980599029) (lf 118757188632596) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1089541) (lf 3293461) (lf 8560226090190170095654) (lf 1089541)) (node (lf 778267) (lf 117660831105064) (lf 778267) (lf 778267)) (node (lf 14698537163) (lf 116558702215196) (lf 14698537163) (lf 14698537163)) (node (lf 16040911015) (lf 129749620613156) (lf 16040911015) (lf 16040911015))) (node (node (lf 5033517067) (lf 3195205) (lf 7748515319844572790844) (lf 5033517067)) (node (lf 1035927981531652258) (lf 954865386523361338) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 63228026216531) (lf 954863188104085558) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449731119) (lf 936856481008582724) (lf 7449731119) (lf 7449731119))) (node (node (lf 936828446616682632) (lf 3457393) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308920467) (lf 1080981569252753494) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 113262583201856) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549845) (lf 108860778528776) (lf 16980549845) (lf 16980549845))) (node (node (lf 48929945346069) (lf 1080953530431176720) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559197) (lf 8264843990133075312664) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738332016672) (lf 122609640030271) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1007735) (lf 9002947938064399990804) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 118759201898546) (lf 13221666949)) (node (lf 1564815) (lf 1597612) (lf 1564815) (lf 1564815)) (node (lf 1941713) (lf 1409064) (lf 1941713) (lf 1941713)) (node (lf 131957033582820) (lf 1099000915765919782) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1206980094170578948) (lf 3457359) (lf 9003056050843736145988) (lf 1206980094170578948)) (node (lf 96218878664843) (lf 981890282822516800) (lf 96218878664843) (lf 96218878664843)) (node (lf 1744981) (lf 14631141466) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323242088) (lf 936859779543466058) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 1135030262339436640) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709622509721) (lf 123159127523406) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440393833) (lf 882782497342259212) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14563877013) (lf 13087473688) (lf 14563877013) (lf 14563877013)) (node (lf 1564847) (lf 1135001674298916888) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 1004421473286946824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 13556596772) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 118760409858116) (lf 11208351879)) (node (lf 12953329821) (lf 878301994572759086) (lf 12953329821) (lf 12953329821)) (node (lf 131405532717255) (lf 1008908577555300392) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943819) (lf 14966898758) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 3473751) (lf 9003056058540317540434) (lf 6346382602072256233604)) (node (lf 129753983303820) (lf 16107044931) (lf 129753983303820) (lf 129753983303820)) (node (lf 16443416787) (lf 7822284274044454305838) (lf 16443416787) (lf 16443416787)) (node (lf 1153054011597586640) (lf 1062972121699680338) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10182981046450943836164) (lf 11544059971) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 94567663992848) (lf 33539064487979) (lf 33539064487979)) (node (lf 16846119067) (lf 131956025983066) (lf 16846119067) (lf 16846119067)) (node (lf 16980599027) (lf 936830091722522644) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 878301993364799516) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 138548666662936) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1099000914021089292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 972892974139195428) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 7231970444888118886438) (lf 1335429)) (node (lf 103914654638221) (lf 11544059944) (lf 103914654638221) (lf 103914654638221)) (node (lf 1035945575865442498) (lf 1008900885000749084) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449944167) (lf 1826852) (lf 7449944167) (lf 7449944167))) (node (node (lf 79174032212100) (lf 3522875) (lf 129756465823826) (lf 79174032212100)) (node (lf 10773348921001831055364) (lf 981891933365026870) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027448465) (lf 1008923970718318632) (lf 14027448465) (lf 14027448465)) (node (lf 16175177901) (lf 1004410480989077554) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187857) (lf 3309923) (lf 1187857) (lf 1187857)) (node (lf 1071961176664227982) (lf 963886879429279828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 8265105215404137693238) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867123) (lf 7748299118475156291592) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838921751) (lf 864780748316999696) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860061) (lf 131951059927056) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266031145116) (lf 1008923972329013334) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 141304224719085) (lf 7748434233061047418900) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630585349) (lf 3522841) (lf 103365502009386) (lf 4630585349)) (node (lf 1319067) (lf 123158389325864) (lf 1319067) (lf 1319067)) (node (lf 14027415749) (lf 131951865233436) (lf 14027415749) (lf 14027415749)) (node (lf 9076870068535266164902) (lf 12819152934) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 3342661) (lf 8560262131081817030716) (lf 13624254603)) (node (lf 22542605918217) (lf 981891933633462330) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222074355730) (lf 102266125090874) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194287) (lf 1004421477313478724) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 3178869) (lf 1204243) (lf 1204243)) (node (lf 1466517) (lf 1135024764781297750) (lf 1466517) (lf 1466517)) (node (lf 66526426882133) (lf 123158187999296) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147495) (lf 127552476479496) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573011789929414664) (lf 734172511369134104) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 139101174472861) (lf 954846689523728408) (lf 139101174472861) (lf 139101174472861)) (node (lf 15101272273) (lf 1004393985495842824) (lf 15101272273) (lf 15101272273)) (node (lf 974943) (lf 8560262109091584475156) (lf 974943) (lf 974943)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 108864268189756) (lf 1543577607)) (node (lf 2214830105) (lf 116561320181844) (lf 2214830105) (lf 2214830105)) (node (lf 1613965) (lf 123156845821992) (lf 1613965) (lf 1613965)) (node (lf 16108036326) (lf 1004410480452206634) (lf 16108036326) (lf 16108036326))) (node (node (lf 95118293049483) (lf 3211601) (lf 7969939304621831503942) (lf 95118293049483)) (node (lf 129205167055019) (lf 1135012670153392192) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327135158341) (lf 16912842876) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132188991568) (lf 972888576562495562) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14161436819) (lf 3441021) (lf 14161436819) (lf 14161436819)) (node (lf 12282388631) (lf 1135039060579942512) (lf 12282388631) (lf 12282388631)) (node (lf 119311374647448) (lf 117661971955796) (lf 119311374647448) (lf 119311374647448)) (node (lf 13872528070710259515496) (lf 97865930522636) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14563877001) (lf 963877532842246168) (lf 14563877001) (lf 14563877001)) (node (lf 11806492703664705601568) (lf 105563317338136) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876163) (lf 122604942032908) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 15570108452) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13356032135) (lf 3359023) (lf 114362497499206) (lf 13356032135)) (node (lf 15100813465) (lf 954870335063883822) (lf 15100813465) (lf 15100813465)) (node (lf 8781650092566125297862) (lf 954868679756480552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 13959299135) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 3359067) (lf 3154255887) (lf 3154255887)) (node (lf 1433647) (lf 16912449603) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 119858445107246) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896979) (lf 1062968266563772504) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537312403) (lf 113262784528419) (lf 10537312403) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 954842291477217296) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843419) (lf 15033368672) (lf 1843419) (lf 1843419)) (node (lf 16846315707) (lf 91269397528596) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698111115) (lf 13087506460) (lf 14698111115) (lf 14698111115)) (node (lf 1459212463387459588) (lf 8855446045267516456984) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7047258181) (lf 14966489108) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 93469628776486) (lf 17248952513) (lf 17248952513)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 103365233573926) (lf 90117)) (node (lf 33537050976269) (lf 963859940924637212) (lf 33537050976269) (lf 33537050976269)) (node (lf 14295801989) (lf 837755296490520604) (lf 14295801989) (lf 14295801989)) (node (lf 7852564549) (lf 909808494965243924) (lf 7852564549) (lf 7852564549))) (node (node (lf 22541666230281) (lf 3277107) (lf 118760812511306) (lf 22541666230281)) (node (lf 1335331) (lf 107214061633582) (lf 1335331) (lf 1335331)) (node (lf 1712209) (lf 14227767336) (lf 1712209) (lf 1712209)) (node (lf 1639378441399517284) (lf 14966997074) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301985295) (lf 3318163) (lf 5301985295) (lf 5301985295)) (node (lf 11142112669538808283150) (lf 963883583041880142) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311307415701) (lf 8265105211006091182126) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 1099008066416705644) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295441557) (lf 119857706909763) (lf 14295441557) (lf 14295441557)) (node (lf 102816351084699) (lf 95667175669776) (lf 102816351084699) (lf 102816351084699)) (node (lf 2072795) (lf 8265096221399022469198) (lf 2072795) (lf 2072795)) (node (lf 68727732019261) (lf 9002776801278559600660) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1597575) (lf 3375377) (lf 8707745999584586399782) (lf 1597575)) (node (lf 12684861589) (lf 107214866432040) (lf 12684861589) (lf 12684861589)) (node (lf 1663051) (lf 102265050841116) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 111057050353700) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 3408193) (lf 129757942218856) (lf 1006739467)) (node (lf 56628540137479) (lf 107214598504502) (lf 56628540137479) (lf 56628540137479)) (node (lf 15101206673) (lf 131949449314344) (lf 15101206673) (lf 15101206673)) (node (lf 1957999) (lf 1062972119552196658) (lf 1957999) (lf 1957999))) (node (node (lf 10035389081661512728584) (lf 3244397) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11289920813158002606098) (lf 1080980466318344227) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804250415315) (lf 116560715481146) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936103172250681428) (lf 91268592222216) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12282159251) (lf 954852740864573456) (lf 12282159251) (lf 12282159251)) (node (lf 106115557187757) (lf 8855391997673941401616) (lf 106115557187757) (lf 106115557187757)) (node (lf 778319) (lf 1135039055815180400) (lf 778319) (lf 778319)) (node (lf 16980549869) (lf 7969876226739257507860) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 7969840210036866383914) (lf 4630683653)) (node (lf 1269911) (lf 107214062059566) (lf 1269911) (lf 1269911)) (node (lf 13624713357) (lf 1008892086491807772) (lf 13624713357) (lf 13624713357)) (node (lf 66528037642341) (lf 1004411579695415334) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7453250302387237781643) (lf 3162443) (lf 8707800059272789360708) (lf 7453250302387237781643)) (node (lf 1333122667058085896) (lf 102265521111098) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 120410953375891) (lf 963875884916981824) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040714415) (lf 1004413780866187334) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422740499) (lf 3375481) (lf 3422740499) (lf 3422740499)) (node (lf 2007229) (lf 119859854639194) (lf 2007229) (lf 2007229)) (node (lf 66526963769429) (lf 8265105220901695832128) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 7969930263337716285448) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893321) (lf 107213927677976) (lf 10268893321) (lf 10268893321)) (node (lf 532543) (lf 864785696656195608) (lf 532543) (lf 532543)) (node (lf 9445746397715736690848) (lf 882810539452432392) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2105583) (lf 936839987327189028) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617434119) (lf 3309863) (lf 127555966140476) (lf 2617434119)) (node (lf 4362346521) (lf 123156846370912) (lf 4362346521) (lf 4362346521)) (node (lf 44535523139655) (lf 837769590141796392) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 14966734898) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293082253) (lf 3227987) (lf 9002983996548232970314) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 14228676692) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610133) (lf 1080981569856733270) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057856721) (lf 1004421478118785104) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190509587) (lf 3408255) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 83572547584016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 138552693194836) (lf 50033349713947) (lf 50033349713947)) (node (lf 2056315) (lf 127552744914956) (lf 2056315) (lf 2056315))) (node (node (lf 3959644179) (lf 89620399194136) (lf 3959644179) (lf 3959644179)) (node (lf 1597507) (lf 113259898847256) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1004400582834143244) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 945863679390810148) (lf 8658067521) (lf 8658067521))))) (node (node (node (node (lf 90119) (lf 3293443) (lf 114360350015526) (lf 90119)) (node (lf 86322065875085) (lf 1008895937198424092) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834057990151) (lf 1008892084880736284) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443580645) (lf 1062972117538930708) (lf 16443580645) (lf 16443580645))) (node (node (lf 9740061028098481635332) (lf 3424567) (lf 115462680232016) (lf 9740061028098481635332)) (node (lf 417827) (lf 13087719478) (lf 417827) (lf 417827)) (node (lf 62128917192721) (lf 16107044904) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980484331) (lf 15571083368) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892722831) (lf 3473761) (lf 13892722831) (lf 13892722831)) (node (lf 96218744414351) (lf 1008919579315667022) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443416725) (lf 113261912113206) (lf 16443416725) (lf 16443416725)) (node (lf 16577880275) (lf 7231754255613330292744) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822122132367603810436) (lf 94568939913232) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9224227824150620029098) (lf 7822284257551779889168) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101239453) (lf 963886876543598676) (lf 15101239453) (lf 15101239453)) (node (lf 14020102025499227619388) (lf 111060607123476) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1335443) (lf 3178773) (lf 8707773021182350671910) (lf 1335443)) (node (lf 778273) (lf 548904) (lf 778273) (lf 778273)) (node (lf 12175256455500754599946) (lf 8265006121918684200988) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257863) (lf 122609640030244) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033287691) (lf 3522881) (lf 9002893911361545863218) (lf 5033287691)) (node (lf 100617059360903) (lf 13087752250) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728595) (lf 11678351406) (lf 1728595) (lf 1728595)) (node (lf 7449960495) (lf 1004411581708681284) (lf 7449960495) (lf 7449960495))) (node (node (lf 114908697043081) (lf 3375473) (lf 114908697043081) (lf 114908697043081)) (node (lf 16308953267) (lf 981902379597906006) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 8265105217603160948794) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549875) (lf 97865662087176) (lf 16980549875) (lf 16980549875))) (node (node (lf 14429905047) (lf 981874338628845584) (lf 14429905047) (lf 14429905047)) (node (lf 16980091067) (lf 774704908015468568) (lf 16980091067) (lf 16980091067)) (node (lf 1827023) (lf 1826879) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 9002902902068126203924) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 107764085456946) (lf 13221568645)) (node (lf 1237135) (lf 107214867365946) (lf 1237135) (lf 1237135)) (node (lf 1712325) (lf 100067101294632) (lf 1712325) (lf 1712325)) (node (lf 13282196226605860044900) (lf 1004421475300212774) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9887580933094851559428) (lf 3342667) (lf 9002956971651933814852) (lf 9887580933094851559428)) (node (lf 10994736874783047434250) (lf 13087801408) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929188018558074372242) (lf 13825835086) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946257) (lf 1062972120894373958) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10403094675) (lf 3506553) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 1080987068958376032) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900403601495457816) (lf 116562057658446) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307817394325) (lf 878304192119652376) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581247) (lf 1008900884732313624) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 909832137216704520) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 12616957988) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 111063828348996) (lf 10134560903)) (node (lf 6510092321) (lf 11544060024) (lf 6510092321) (lf 6510092321)) (node (lf 100949364644900102929465358) (lf 1008906378532012072) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960235) (lf 13154115652) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246853) (lf 3359063) (lf 9002983999846767853648) (lf 10537246853)) (node (lf 130304812884109) (lf 15033983072) (lf 130304812884109) (lf 130304812884109)) (node (lf 134704738771155) (lf 1135030262943416416) (lf 134704738771155) (lf 134704738771155)) (node (lf 1085498367919587536) (lf 1099000918584492112) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83418980732527781374738436) (lf 107212852977692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581209) (lf 85771570872336) (lf 1581209) (lf 1581209)) (node (lf 14698569931) (lf 14362280022) (lf 14698569931) (lf 14698569931)) (node (lf 8255332411) (lf 9002956940865608237068) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361555) (lf 107212853018652) (lf 10537361555) (lf 10537361555)) (node (lf 680003) (lf 123155503644696) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1004417075508805644) (lf 1990851) (lf 1990851)) (node (lf 8657969249) (lf 1098986069003108388) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1106053) (lf 3211529) (lf 129753513033766) (lf 1106053)) (node (lf 12684861595) (lf 107212853674012) (lf 12684861595) (lf 12684861595)) (node (lf 12027736550504384708614) (lf 864785696924631068) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 516132) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432581) (lf 3391803) (lf 134154378182736) (lf 84122371432581)) (node (lf 1315073083908046852) (lf 954870335600754742) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 12396716473473078771728) (lf 1080980466318344232) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507057823917) (lf 16376127604) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892706439) (lf 3162467) (lf 13892706439) (lf 13892706439)) (node (lf 855780147877691534) (lf 1135020366734786638) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48934106587207) (lf 131953610063926) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 81372987424776) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 878301992559493136) (lf 3691192343) (lf 3691192343)) (node (lf 1548349) (lf 117657408552976) (lf 1548349) (lf 1548349)) (node (lf 2072789) (lf 9298239993616737894484) (lf 2072789) (lf 2072789)) (node (lf 16980599021) (lf 127553281785876) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 872488965) (lf 3326229) (lf 9002947947960004640806) (lf 872488965)) (node (lf 188431) (lf 119857706909736) (lf 188431) (lf 188431)) (node (lf 15772278987) (lf 117658213859356) (lf 15772278987) (lf 15772278987)) (node (lf 16577781959) (lf 129757338239012) (lf 16577781959) (lf 16577781959))) (node (node (lf 9597722763) (lf 3227973) (lf 7969876248729490063420) (lf 9597722763)) (node (lf 1035923583015338118) (lf 954870335869190202) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 63227757748243) (lf 100067101835318) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194347) (lf 1004417079266902084) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155233932) (lf 3482023) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 102816619585683) (lf 1080981571400237142) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 116561118134336) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 111059801817096) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143619751945) (lf 107212048367632) (lf 18143619751945) (lf 18143619751945)) (node (lf 16980123837) (lf 702645112806801432) (lf 16980123837) (lf 16980123837)) (node (lf 12987084341976450662432) (lf 122610042732607) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1007727) (lf 7969939277134040809492) (lf 1007727) (lf 1007727)))) (node (node (node (lf 882786900221427845) (lf 3195173) (lf 127555295051826) (lf 882786900221427845)) (node (lf 1826959) (lf 113261241720910) (lf 1826959) (lf 1826959)) (node (lf 1712269) (lf 113261241024552) (lf 1712269) (lf 1712269)) (node (lf 131957033582820) (lf 12819185706) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 86321394720907) (lf 3490127) (lf 9003074065242245660740) (lf 86321394720907)) (node (lf 129204361732267) (lf 1008911880586788928) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972369477) (lf 15033794656) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577312605488510992464) (lf 1004417079669555274) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 1135030264486920288) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622493337) (lf 131955220676686) (lf 123709622493337) (lf 123709622493337)) (node (lf 70926621122665) (lf 936825693676011532) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10805780617) (lf 927848735823216664) (lf 10805780617) (lf 10805780617)) (node (lf 1581121) (lf 95667712540696) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 1062954524547579912) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 13959299108) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355835527) (lf 3260715) (lf 127556503011396) (lf 13355835527)) (node (lf 15100813469) (lf 11678277678) (lf 15100813469) (lf 15100813469)) (node (lf 113813078204559) (lf 1080966172666970152) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 13557555274) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3490135) (lf 9003056061838852423768) (lf 1171471)) (node (lf 1062952877763674252) (lf 16107724912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14295916693) (lf 113261375242286) (lf 14295916693) (lf 14295916693)) (node (lf 1990771) (lf 1098993765584617535) (lf 1990771) (lf 1990771))) (node (node (lf 10182981046451145187332) (lf 107214061027363) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 67624059232299) (lf 819734300642836496) (lf 67624059232299) (lf 67624059232299)) (node (lf 120410684874907) (lf 14630715482) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599019) (lf 945837291111481364) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 837759151358033948) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 954846691940007960) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 122605478903828) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 1098993765584617508) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 7453331373773036159014) (lf 1597573)) (node (lf 10805813389) (lf 13087637544) (lf 10805813389) (lf 10805813389)) (node (lf 963883583311200390) (lf 94568469954588) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986815079) (lf 122607492284452) (lf 7986815079) (lf 7986815079))) (node (node (lf 83572078723204) (lf 3277117) (lf 134154512400466) (lf 83572078723204)) (node (lf 1315106069256880132) (lf 1008906383028650038) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 132506252353743) (lf 1008926169741606952) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980484325) (lf 1004411580500721714) (lf 16980484325) (lf 16980484325))) (node (node (lf 44531361898509) (lf 3342691) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 963886881576763476) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 105565599039546) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 68727329415253) (lf 9002677715489687502856) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10268893331) (lf 10939924496) (lf 10268893331) (lf 10268893331)) (node (lf 68723839311901) (lf 9664659472) (lf 68723839311901) (lf 68723839311901)) (node (lf 1826911) (lf 9298167937122211463254) (lf 1826911) (lf 1826911)) (node (lf 17249050869) (lf 9002812830075578630164) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 107763548586026) (lf 1409392645)) (node (lf 1319063) (lf 131952334995496) (lf 1319063) (lf 1319063)) (node (lf 1712331) (lf 10469965852) (lf 1712331) (lf 1712331)) (node (lf 1908841) (lf 14966636582) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 3162439) (lf 7969885260326791331908) (lf 11476787339)) (node (lf 57727112241189) (lf 1008908582051905594) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410953392339) (lf 1135009372222488634) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943823) (lf 1044942872669577284) (lf 16040943823) (lf 16040943823))) (node (node (lf 1543675923) (lf 3277173) (lf 1543675923) (lf 1543675923)) (node (lf 2007219) (lf 1135024766928781398) (lf 2007219) (lf 2007219)) (node (lf 48934106603545) (lf 131954281152576) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147479) (lf 129751499767816) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573015638421454856) (lf 702645109250031640) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12684992669) (lf 1008889885857480728) (lf 12684992669) (lf 12684992669)) (node (lf 17248821465) (lf 9127321608) (lf 17248821465) (lf 17248821465)) (node (lf 909375) (lf 9003056024455457079316) (lf 909375) (lf 909375)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 111063291478076) (lf 2617319431)) (node (lf 2214830097) (lf 117659288232022) (lf 2214830097) (lf 2214830097)) (node (lf 15906414733) (lf 131952938975272) (lf 15906414733) (lf 15906414733)) (node (lf 16108036324) (lf 1004418177033715754) (lf 16108036324) (lf 16108036324))) (node (node (lf 10537246859) (lf 3244369) (lf 9002956972751445442630) (lf 10537246859)) (node (lf 6862972516324592599178) (lf 13825064995) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 46734814781461) (lf 1008922876307046484) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192107241) (lf 1004421477716131914) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577388723) (lf 138549404860536) (lf 16577388723) (lf 16577388723)) (node (lf 123159866687640) (lf 119860995244116) (lf 123159866687640) (lf 123159866687640)) (node (lf 13872528070710259515480) (lf 103363488743436) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 7969714099905612644488) (lf 981891931351760920) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11806492703664705601568) (lf 8043645190834743672856) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876131) (lf 1004393985764278284) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 15838576676) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7305658333200028598407) (lf 3506479) (lf 118760544075846) (lf 7305658333200028598407)) (node (lf 12953329809) (lf 963877534318641198) (lf 12953329809) (lf 12953329809)) (node (lf 8191291231262545068174) (lf 1008911876090232872) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930667) (lf 13960208464) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3391835) (lf 5301739535) (lf 5301739535)) (node (lf 25841409253391) (lf 16913031292) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564368581) (lf 123156980039726) (lf 14564368581) (lf 14564368581)) (node (lf 7986896947) (lf 1062972122102333528) (lf 7986896947) (lf 7986896947))) (node (node (lf 14295408787) (lf 116561319460899) (lf 14295408787) (lf 14295408787)) (node (lf 94905178124558541550600218) (lf 1008885487810969616) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386011) (lf 138553498501216) (lf 16980386011) (lf 16980386011)) (node (lf 16846119099) (lf 7231871355800711905300) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698373275) (lf 927831143905607708) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259480481796) (lf 1080947481506611224) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258149) (lf 1004400583371014164) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 6936741474914936373286) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 155653) (lf 3227907) (lf 107763280150566) (lf 155653)) (node (lf 10477894764999764770828) (lf 963877533110681628) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15369543813) (lf 864776894657396764) (lf 15369543813) (lf 15369543813)) (node (lf 7852564517) (lf 1004417076045676564) (lf 7852564517) (lf 7852564517))) (node (node (lf 79790579942186610048679940) (lf 3309875) (lf 127556905664586) (lf 79790579942186610048679940)) (node (lf 303139) (lf 837769597188259894) (lf 303139) (lf 303139)) (node (lf 62128917192783) (lf 14362001448) (lf 62128917192783) (lf 62128917192783)) (node (lf 1639378441600868452) (lf 14497079384) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9731956875) (lf 3375457) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594852390) (lf 981897979403911246) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 134704738771093) (lf 7084387493895012302902) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846332147) (lf 5460866824533992112136) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312389) (lf 878285499884830736) (lf 10537312389) (lf 10537312389)) (node (lf 138001260109995) (lf 100065222246416) (lf 138001260109995) (lf 138001260109995)) (node (lf 1794205) (lf 8855392031758801862734) (lf 1794205) (lf 1794205)) (node (lf 70926889558125) (lf 103364025614356) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1204363) (lf 3457297) (lf 9002893904764476096550) (lf 1204363)) (node (lf 12684861581) (lf 105564055535656) (lf 12684861581) (lf 12684861581)) (node (lf 58829979639883) (lf 8264979100320919928860) (lf 58829979639883) (lf 58829979639883)) (node (lf 6912794663) (lf 122609103093796) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885787659) (lf 3440961) (lf 134155988795496) (lf 2885787659)) (node (lf 88858040197222780681601030) (lf 1135007172595253302) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174948497) (lf 1135039055815114792) (lf 16174948497) (lf 16174948497)) (node (lf 7584211023) (lf 882808887433527356) (lf 7584211023) (lf 7584211023))) (node (node (lf 79724190736521) (lf 3309933) (lf 79724190736521) (lf 79724190736521)) (node (lf 11289920815357025861650) (lf 1080980469741125716) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 119311441649815) (lf 123157785346106) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724918087124272316500) (lf 7674593206973476683784) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14429642899) (lf 954870333050617872) (lf 14429642899) (lf 14429642899)) (node (lf 139101174472891) (lf 954842293893496848) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 122604673818632) (lf 1843423) (lf 1843423)) (node (lf 16980549821) (lf 8560172037099036901396) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 9002893906963499352106) (lf 4630814725)) (node (lf 1269903) (lf 100067102187574) (lf 1269903) (lf 1269903)) (node (lf 1941707) (lf 9298167905236374257692) (lf 1941707) (lf 1941707)) (node (lf 62129454227497) (lf 1004413778718703654) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1155085) (lf 3195211) (lf 9002947964452679057476) (lf 1155085)) (node (lf 1400875) (lf 1135009371618508858) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 1008911881190768704) (lf 133605092909203) (lf 133605092909203)) (node (lf 8855513644349823500462) (lf 1004417079401119814) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570224147) (lf 3408249) (lf 5570224147) (lf 5570224147)) (node (lf 2007189) (lf 1135026963804553306) (lf 2007189) (lf 2007189)) (node (lf 53332287332377) (lf 1008911877701107776) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577880279) (lf 8560226073697495678984) (lf 16577880279) (lf 16577880279))) (node (node (lf 119307280507017) (lf 878297595049787416) (lf 119307280507017) (lf 119307280507017)) (node (lf 516155) (lf 11543969816) (lf 516155) (lf 516155)) (node (lf 843877) (lf 1004410478170505224) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 1062940778772611108) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764917767) (lf 3326247) (lf 129754989428796) (lf 4764917767)) (node (lf 6509830169) (lf 123158389948512) (lf 6509830169) (lf 6509830169)) (node (lf 61028331806795) (lf 12214255656) (lf 61028331806795) (lf 61028331806795)) (node (lf 7315742763) (lf 12819333180) (lf 7315742763) (lf 7315742763))) (node (node (lf 10537279629) (lf 3277139) (lf 9003074068540780544074) (lf 10537279629)) (node (lf 103915460059277) (lf 14362894422) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135043605) (lf 117659287879766) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314385) (lf 1062963868517261392) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15944596496389) (lf 3441023) (lf 15944596496389) (lf 15944596496389)) (node (lf 1581239) (lf 8264825971336519286800) (lf 1581239) (lf 1581239)) (node (lf 12765570287405265141786) (lf 119861129461846) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8389615707) (lf 129751768203276) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959644171) (lf 107212585238552) (lf 3959644171) (lf 3959644171)) (node (lf 565315) (lf 116558433779736) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 882782499154460684) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 972885277557686308) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 155655) (lf 3318163) (lf 115459861659686) (lf 155655)) (node (lf 10537361557) (lf 1008913529384468508) (lf 10537361557) (lf 10537361557)) (node (lf 12027736550504854511682) (lf 1080949679992406044) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638241477) (lf 1099000914557960212) (lf 15638241477) (lf 15638241477))) (node (node (lf 9740061028098951421958) (lf 3506487) (lf 118761215164496) (lf 9740061028098951421958)) (node (lf 1368227) (lf 927841589735833654) (lf 1368227) (lf 1368227)) (node (lf 1513271053890756686) (lf 983080) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 15906726061) (lf 15839256684) (lf 15906726061) (lf 15906726061))) (node (node (lf 11745222795) (lf 3490145) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971431) (lf 1080977171206242382) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470204565) (lf 116560447045686) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 7453115184498247565320) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 107213927612432) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 8265006115321614434320) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2072801) (lf 8855446078252865290324) (lf 2072801) (lf 2072801)) (node (lf 14020102025499227553852) (lf 114359142055956) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1597587) (lf 3195157) (lf 9002920926362240368678) (lf 1597587)) (node (lf 221207) (lf 1597480) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 864776898415689756) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15638257831) (lf 122610042732580) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885902347) (lf 3547567) (lf 9002947954557074407474) (lf 2885902347)) (node (lf 127005875364007) (lf 927843788759089210) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618231379) (lf 1135002775152721966) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927759) (lf 909834883244310596) (lf 7449927759) (lf 7449927759))) (node (node (lf 114909770817673) (lf 3408241) (lf 114909770817673) (lf 114909770817673)) (node (lf 12550824083) (lf 1008923975214694486) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 9298167921729048674362) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16443662549) (lf 103363220307976) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 981891930814890000) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 7084252369413516525592) (lf 139100906021037) (lf 139100906021037)) (node (lf 1843297) (lf 1564767) (lf 1843297) (lf 1843297)) (node (lf 1056879) (lf 7748542319452104507412) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 114361155321906) (lf 10000375941)) (node (lf 1564823) (lf 105564660326464) (lf 1564823) (lf 1564823)) (node (lf 15906513093) (lf 102266124582952) (lf 15906513093) (lf 15906513093)) (node (lf 13282160193960349040680) (lf 1044926379995160614) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887580933094851559428) (lf 3359055) (lf 8560262135479863541828) (lf 9887580933094851559428)) (node (lf 10994736881380117200906) (lf 927847087293972544) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206032956583854226) (lf 14228488276) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129722695761) (lf 1098987168514752575) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 3539321) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 123156242038880) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709622509781) (lf 117661569302606) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577650871) (lf 7674512144379207122956) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876937) (lf 864780748853870616) (lf 10268876937) (lf 10268876937)) (node (lf 1564859) (lf 1080958478770372632) (lf 1564859) (lf 1564859)) (node (lf 942183) (lf 936853734980976648) (lf 942183) (lf 942183)) (node (lf 2056383) (lf 13153894436) (lf 2056383) (lf 2056383)))) (node (node (node (lf 11208302727) (lf 3506473) (lf 114362363281476) (lf 11208302727)) (node (lf 10805813401) (lf 13087637624) (lf 10805813401) (lf 10805813401)) (node (lf 100949364644900102929432590) (lf 864793387331960872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846266603) (lf 14966882372) (lf 16846266603) (lf 16846266603))) (node (node (lf 11610988677) (lf 3408215) (lf 9003074071839315427408) (lf 11610988677)) (node (lf 103365704237196) (lf 16107044899) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311307530389) (lf 138550008840312) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153054011731837136) (lf 1004421478253002834) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981046451145187346) (lf 10939293736) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 12886392984) (lf 7822122127965194256400) (lf 12886392984) (lf 12886392984)) (node (lf 16846119123) (lf 138552827412566) (lf 16846119123) (lf 16846119123)) (node (lf 8255266875) (lf 9932406804) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537361547) (lf 94568940011548) (lf 10537361547) (lf 10537361547)) (node (lf 1614019) (lf 131951596797976) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1004418175020449804) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 972891874627551268) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 134151559610406) (lf 1138821)) (node (lf 88521223348365) (lf 1134996726765027356) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 11544002588) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099008067021611204) (lf 1564708) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 684626317392527492) (lf 3440955) (lf 118761349382226) (lf 684626317392527492)) (node (lf 1315106069458231330) (lf 963877534855512118) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15101206735) (lf 116556286296104) (lf 15101206735) (lf 15101206735)) (node (lf 16980517101) (lf 16375513183) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892968591) (lf 3228003) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664260774) (lf 1135020368882270286) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106488855) (lf 12214796342) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 7231790284410349322248) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 837759150552727568) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026781) (lf 119856431841296) (lf 35738222026781) (lf 35738222026781)) (node (lf 1745053) (lf 8265123247394833252438) (lf 1745053) (lf 1745053)) (node (lf 139105067180221) (lf 129752305074196) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 9002956955159259398182) (lf 1409359877)) (node (lf 778263) (lf 119859854393384) (lf 778263) (lf 778263)) (node (lf 13893197963) (lf 119857237147676) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 134155384815652) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 3260741) (lf 9002893916859104002108) (lf 10403029131)) (node (lf 1035927981061849222) (lf 963872585778118714) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438002440724053245970) (lf 864793394579767354) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194343) (lf 945863680263340100) (lf 16175194343) (lf 16175194343))) (node (node (lf 936836693155233928) (lf 3506545) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8929061901273685835922) (lf 117658683899990) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777753) (lf 117660629778496) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 114358336749576) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945329673) (lf 1134996725959720976) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115557073053) (lf 94568200863768) (lf 106115557073053) (lf 106115557073053)) (node (lf 12987084341976450596896) (lf 134155384815679) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 1007711) (lf 8560235087493820203028) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1105927) (lf 3227941) (lf 129754318340146) (lf 1105927)) (node (lf 8191210140627507527822) (lf 113262785298510) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906513037) (lf 116559775957032) (lf 15906513037) (lf 15906513037)) (node (lf 131957033582820) (lf 14966669354) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95117487743115) (lf 3539279) (lf 7969930297422576746566) (lf 95117487743115)) (node (lf 102815948431499) (lf 1080969474624847936) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327403610195) (lf 16107536496) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577380161132323242064) (lf 945866978798223434) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 131954482544752) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123159866687700) (lf 13825409102) (lf 123159866687700) (lf 123159866687700)) (node (lf 66528306077785) (lf 91268860657676) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 119307817394313) (lf 954870333587488792) (lf 119307817394313) (lf 119307817394313)) (node (lf 1441187619047702560) (lf 8855274908481676066840) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1925349) (lf 1062972116733624328) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 14093533220) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208417415) (lf 3309867) (lf 129755526299716) (lf 11208417415)) (node (lf 10805780625) (lf 13087653934) (lf 10805780625) (lf 10805780625)) (node (lf 131405532717199) (lf 1135009369000722472) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 13556768842) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973579) (lf 3539287) (lf 9003074076237361938520) (lf 1140973579)) (node (lf 1062952877763674252) (lf 1597560) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704470319301) (lf 116559910174766) (lf 134704470319301) (lf 134704470319301)) (node (lf 7852679251) (lf 1099000918718709842) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876947) (lf 102265520676922) (lf 10268876947) (lf 10268876947)) (node (lf 32439015923739) (lf 864770297587630096) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956382669815962) (lf 138553095848026) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 972858889278357524) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 878304192388087836) (lf 14698111123) (lf 14698111123)) (node (lf 1613893) (lf 8265105198911463276568) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1004393986301149204) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 1099005860212703268) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 7969840207837843128358) (lf 1138823)) (node (lf 12684894365) (lf 100066497314856) (lf 12684894365) (lf 12684894365)) (node (lf 1035941177349128326) (lf 95667980976156) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 107758515421220) (lf 7047274567) (lf 7047274567))) (node (node (lf 83572548509830) (lf 3326269) (lf 127557845188696) (lf 83572548509830)) (node (lf 1368103) (lf 1008913531129298998) (lf 1368103) (lf 1368103)) (node (lf 123709085573265) (lf 1080987063388209192) (lf 123709085573265) (lf 123709085573265)) (node (lf 15906676909) (lf 1004413779524010034) (lf 15906676909) (lf 15906676909))) (node (node (lf 44531361882121) (lf 3211625) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 981901277938794580) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 8265006138411358617658) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867109) (lf 9127100424) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893319) (lf 13087408144) (lf 10268893319) (lf 10268893319)) (node (lf 1423172670715281436) (lf 138548129792016) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 794719) (lf 1080981566367072342) (lf 794719) (lf 794719)) (node (lf 17249050861) (lf 7305793440084505690132) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 114360618450986) (lf 2483134469)) (node (lf 1319055) (lf 131954482479144) (lf 1319055) (lf 1319055)) (node (lf 15906513099) (lf 138548935098396) (lf 15906513099) (lf 15906513099)) (node (lf 66528037642343) (lf 1004400584578973734) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 3211591) (lf 9002902928456405270596) (lf 11476885643)) (node (lf 57727112241161) (lf 1008913531397734458) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092925651) (lf 12886310976) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040943791) (lf 1062957271447494724) (lf 16040943791) (lf 16040943791))) (node (node (lf 1812111379) (lf 3309941) (lf 1812111379) (lf 1812111379)) (node (lf 12685041813) (lf 1008926176385433690) (lf 12685041813) (lf 12685041813)) (node (lf 66526963769431) (lf 12885884992) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 134149546344456) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573015638421438472) (lf 878287699444989976) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 16980091053) (lf 83570937102360) (lf 16980091053) (lf 16980091053)) (node (lf 15101272225) (lf 12818907144) (lf 15101272225) (lf 15101272225)) (node (lf 115457138689183988937637950) (lf 11140382756) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 114361826410556) (lf 4764803079)) (node (lf 4362346525) (lf 117660831809622) (lf 4362346525) (lf 4362346525)) (node (lf 1941645) (lf 11543707688) (lf 1941645) (lf 1941645)) (node (lf 1925227) (lf 1004421475568648234) (lf 1925227) (lf 1925227))) (node (node (lf 11610988683) (lf 3293521) (lf 9002983994349209714758) (lf 11610988683)) (node (lf 8633913991695816810658) (lf 13825761358) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135158293) (lf 116559776251988) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507192107217) (lf 1044946171204460618) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 138551552344184) (lf 12282290327) (lf 12282290327)) (node (lf 123159866671256) (lf 123159530176596) (lf 123159866671256) (lf 123159866671256)) (node (lf 13872496543863466164312) (lf 107761535320076) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 1008895936929988632) (lf 1269787) (lf 1269787)) (node (lf 1441222253865320480) (lf 8265006119719660945432) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1925351) (lf 12818939916) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 16375513124) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1122313) (lf 3522863) (lf 127556637229126) (lf 1122313)) (node (lf 15100813457) (lf 981891932828155950) (lf 15100813457) (lf 15100813457)) (node (lf 8781650092566125297806) (lf 1080969471201902632) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930661) (lf 13959422032) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 3154239499) (lf 3440987) (lf 3154239499) (lf 3154239499)) (node (lf 61026049810471) (lf 954876381639639118) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443449557) (lf 131953073193006) (lf 16443449557) (lf 16443449557)) (node (lf 8255332435) (lf 1098997064119550015) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537345173) (lf 117660831105059) (lf 10537345173) (lf 10537345173)) (node (lf 103916399648939) (lf 1134986279256391696) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794261) (lf 16107110512) (lf 1794261) (lf 1794261)) (node (lf 9298289549712696230074) (lf 7748380189865518874644) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8043618171440365453450) (lf 927848736091652124) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 9298239960631389061144) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 882786897200971796) (lf 7852630117) (lf 7852630117)) (node (lf 1157563658807279808) (lf 7453250308979743342630) (lf 1157563658807279808) (lf 1157563658807279808)))))) (node (node (node (node (node (lf 286725) (lf 3260675) (lf 108862791794726) (lf 286725)) (node (lf 10478020867438799962132) (lf 981874339434151964) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1026937276495052932) (lf 10469310492) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 1004418175557320724) (lf 6778560549) (lf 6778560549))) (node (node (lf 9739988966106397196292) (lf 3326259) (lf 129755928952906) (lf 9739988966106397196292)) (node (lf 319523) (lf 878304194132918326) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 14630469672) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091627) (lf 14967046232) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731956871) (lf 3408225) (lf 9731956871) (lf 9731956871)) (node (lf 11142328850567594852366) (lf 981897981551394894) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443416773) (lf 102266795671606) (lf 16443416773) (lf 16443416773)) (node (lf 16443662547) (lf 630578717038575624) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295474325) (lf 734172510832263184) (lf 14295474325) (lf 14295474325)) (node (lf 138001260044443) (lf 102264245534736) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843413) (lf 954876378753957966) (lf 1843413) (lf 1843413)) (node (lf 68727329366077) (lf 107762072190996) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1335435) (lf 3490065) (lf 7969885243834116915238) (lf 1335435)) (node (lf 6936696433977169445004) (lf 327715) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 50033081278475) (lf 837755300651417628) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040927463) (lf 114355585286180) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033271307) (lf 3473729) (lf 134156257230956) (lf 5033271307)) (node (lf 88859811084653856798556166) (lf 1135014320695902262) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353681) (lf 837765199745728558) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584210991) (lf 1004411581171810364) (lf 7584210991) (lf 7584210991))) (node (node (lf 114908697059465) (lf 3342701) (lf 114908697059465) (lf 114908697059465)) (node (lf 12550856883) (lf 1080980471888609364) (lf 12550856883) (lf 12550856883)) (node (lf 135804116164807) (lf 131953878499386) (lf 135804116164807) (lf 135804116164807)) (node (lf 13724936101522781798484) (lf 8560036922513145774088) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282159239) (lf 963859940119330832) (lf 12282159239) (lf 12282159239)) (node (lf 12685107373) (lf 9298113855443775946768) (lf 12685107373) (lf 12685107373)) (node (lf 1827035) (lf 14965792804) (lf 1827035) (lf 1827035)) (node (lf 16980484285) (lf 9002893894868871446548) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9002956957358282653738) (lf 9463472261)) (node (lf 1564827) (lf 107214598930486) (lf 1564827) (lf 1564827)) (node (lf 1663117) (lf 1134992876326813724) (lf 1663117) (lf 1663117)) (node (lf 66527500738601) (lf 1004417077253636134) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 15944059559947) (lf 3244363) (lf 7969939303522319876164) (lf 15944059559947)) (node (lf 32438747488267) (lf 1135014320964337722) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056162730178) (lf 105564659974208) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1974385) (lf 1004418178912763974) (lf 1974385) (lf 1974385))) (node (node (lf 5570453523) (lf 3424633) (lf 5570453523) (lf 5570453523)) (node (lf 134153036513428) (lf 1135026965952036954) (lf 134153036513428) (lf 134153036513428)) (node (lf 66526426865689) (lf 9298167925027583557696) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577880247) (lf 9002956938666584981512) (lf 16577880247) (lf 16577880247))) (node (node (lf 14563877015) (lf 878301993096364056) (lf 14563877015) (lf 14563877015)) (node (lf 516151) (lf 954857689203769368) (lf 516151) (lf 516151)) (node (lf 876645) (lf 891817738707189768) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 11408850980) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4765048839) (lf 3375401) (lf 134153036005436) (lf 4765048839)) (node (lf 4362346513) (lf 131952939393136) (lf 4362346513) (lf 4362346513)) (node (lf 61028331806791) (lf 954863182198259752) (lf 61028331806791) (lf 61028331806791)) (node (lf 8255266891) (lf 12617244732) (lf 8255266891) (lf 8255266891))) (node (node (lf 11611021453) (lf 3293523) (lf 9002956978249003581520) (lf 11611021453)) (node (lf 130304812884139) (lf 14631329882) (lf 130304812884139) (lf 130304812884139)) (node (lf 14564368595) (lf 1080983768879988826) (lf 14564368595) (lf 14564368595)) (node (lf 9445818464107210014928) (lf 1062972121565462608) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 46731190542357) (lf 3506559) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499289) (lf 702640709391581200) (lf 1499289) (lf 1499289)) (node (lf 12765696389844703002650) (lf 123159664394326) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615675) (lf 134149814779916) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107127819) (lf 1135014318682636312) (lf 6107127819) (lf 6107127819)) (node (lf 581699) (lf 117657945423896) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1004410478438940684) (lf 1925315) (lf 1925315)) (node (lf 8658034785) (lf 1044942872669356068) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 118758396592166) (lf 155659)) (node (lf 103914386186381) (lf 1080953531236483100) (lf 103914386186381) (lf 103914386186381)) (node (lf 12027664488512300269574) (lf 85769960357916) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443613413) (lf 122606686879780) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740061028098951421956) (lf 3522871) (lf 127557308317776) (lf 9740061028098951421956)) (node (lf 1400995) (lf 927848737836482614) (lf 1400995) (lf 1400995)) (node (lf 1513262256791076880) (lf 16912449576) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 139104396091621) (lf 15838576735) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706443) (lf 3514795) (lf 13892706443) (lf 13892706443)) (node (lf 131403384971407) (lf 1080977173353726030) (lf 131403384971407) (lf 131403384971407)) (node (lf 9002984002601856041108) (lf 117659958689846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315731) (lf 8707493781512778776584) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910035) (lf 878297594512916496) (lf 1677910035) (lf 1677910035)) (node (lf 9224227824150619963546) (lf 113259361976336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843357) (lf 1008922872817385556) (lf 1843357) (lf 1843357)) (node (lf 139105067245805) (lf 115458653700116) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 7969930279830390702118) (lf 7158066364012550996100)) (node (lf 221199) (lf 113262784528424) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 113260167282716) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911047) (lf 127550328922148) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033385995) (lf 3178821) (lf 9002956961756329164850) (lf 5033385995)) (node (lf 819750800901554310) (lf 927848738104918074) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 63228026200147) (lf 12215222326) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449927727) (lf 1004413780731969604) (lf 7449927727) (lf 7449927727))) (node (node (lf 720655664502898824) (lf 3441009) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16308986035) (lf 1008923977362178134) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002144061571222) (lf 1135009369001230394) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 107761266884616) (lf 16980549861) (lf 16980549861))) (node (node (lf 13745439023113) (lf 1008895936393117712) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 85772107743256) (lf 12953559213) (lf 12953559213)) (node (lf 12987084341976450662480) (lf 122608834625599) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 1056863) (lf 7748569341049868779540) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3522847) (lf 115460666966066) (lf 13221601413)) (node (lf 1826967) (lf 1409187) (lf 1826967) (lf 1826967)) (node (lf 14027366541) (lf 105564659515432) (lf 14027366541) (lf 14027366541)) (node (lf 13282196222757368004648) (lf 1062972118746890278) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1206973497100812292) (lf 3408207) (lf 9002983993249698086980) (lf 1206973497100812292)) (node (lf 102816082665643) (lf 963875884313002048) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056095482002) (lf 14362706006) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225898279995991999184976) (lf 1099000917913403462) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 123158389522528) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441764505) (lf 119860592590926) (lf 119311441764505) (lf 119311441764505)) (node (lf 1112522164304265398) (lf 9395535884) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280490633) (lf 10200834072) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564855) (lf 94568201519128) (lf 1564855) (lf 1564855)) (node (lf 942187) (lf 1004418174752014344) (lf 942187) (lf 942187)) (node (lf 2023663) (lf 13288128548) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13355786375) (lf 3162411) (lf 115461874925636) (lf 13355786375)) (node (lf 10805813393) (lf 138550009159804) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967751) (lf 12482723880) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726059) (lf 13289119814) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611119757) (lf 3424599) (lf 9002984000946279481426) (lf 11611119757)) (node (lf 129754989961386) (lf 16107462768) (lf 129754989961386) (lf 129754989961386)) (node (lf 14295916741) (lf 105564793733166) (lf 14295916741) (lf 14295916741)) (node (lf 1153054011731804368) (lf 1062964968028889170) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10182981044251920580612) (lf 13087637539) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1531963) (lf 8855139796094808195088) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 123159932829786) (lf 14698569883) (lf 14698569883)) (node (lf 8255135803) (lf 882786895388770324) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 819744752848519196) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 10201530392) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 1004421473555382284) (lf 1597603) (lf 1597603)) (node (lf 8657838145) (lf 1044949469739221028) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 7453286337776762372134) (lf 1204357)) (node (lf 10805813397) (lf 1135014318951071772) (lf 10805813397) (lf 10805813397)) (node (lf 118211393151111) (lf 954857689472204828) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892455) (lf 778276) (lf 1892455) (lf 1892455))) (node (node (lf 684626317392527492) (lf 3506491) (lf 127557442535506) (lf 684626317392527492)) (node (lf 10773348921001831055364) (lf 981884785264377910) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16174948559) (lf 1135023662652096552) (lf 16174948559) (lf 16174948559)) (node (lf 139104396091565) (lf 16376389748) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7600842263877932630150) (lf 3260771) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1071961176664260750) (lf 963886874261880867) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 47834326425623) (lf 138550679928886) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007157) (lf 7674512142180183867400) (lf 2007157) (lf 2007157))) (node (node (lf 3691175955) (lf 878304191582781456) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311931) (lf 123154966773776) (lf 68723839311931) (lf 68723839311931)) (node (lf 2072733) (lf 8855446079352376918102) (lf 2072733) (lf 2072733)) (node (lf 16980598973) (lf 134150351650836) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 97867943788586) (lf 2483101701)) (node (lf 86441664369572614215221262) (lf 123156241842216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 123155772080156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15503777959) (lf 1004396186532397094) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3293509) (lf 9002956967253887303740) (lf 11476770955)) (node (lf 8486322024707295297670) (lf 981886984287633466) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020455122562727954) (lf 12483657786) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194319) (lf 1004418178778546244) (lf 16175194319) (lf 16175194319))) (node (node (lf 936836693155217544) (lf 3539313) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1548467) (lf 117660831383638) (lf 1548467) (lf 1548467)) (node (lf 53332287348821) (lf 119859653066816) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 118756383326216) (lf 2023543) (lf 2023543))) (node (node (lf 10330573015638421454868) (lf 1135014318145765392) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 139101174472877) (lf 10200875032) (lf 139101174472877) (lf 139101174472877)) (node (lf 106390194929471083827036192) (lf 860264503768612872) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 974959) (lf 9002956945263654748180) (lf 974959) (lf 974959)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 107764756545596) (lf 1006706695)) (node (lf 1318945) (lf 116559776604244) (lf 1318945) (lf 1318945)) (node (lf 1941701) (lf 117659287601192) (lf 1941701) (lf 1941701)) (node (lf 15638249700) (lf 1004400584847409194) (lf 15638249700) (lf 15638249700))) (node (node (lf 9731940491) (lf 3178833) (lf 9002947965552190685254) (lf 9731940491)) (node (lf 102816082649227) (lf 105564055994432) (lf 102816082649227) (lf 102816082649227)) (node (lf 48933972369429) (lf 1409144) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577380161132323209296) (lf 1004418179181199434) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 12282388647) (lf 1135039058432458864) (lf 12282388647) (lf 12282388647)) (node (lf 1008925627905638552) (lf 138552290541646) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 113643749955258445950943320) (lf 93467883945996) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14563942553) (lf 963859940656201752) (lf 14563942553) (lf 14563942553)) (node (lf 1441222253865320508) (lf 837753101628162072) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1990885) (lf 1004384090159480844) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 14496235556) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355901063) (lf 3326251) (lf 134153572876356) (lf 13355901063)) (node (lf 12953329817) (lf 927848737299611694) (lf 12953329817) (lf 12953329817)) (node (lf 131405532684431) (lf 12885426216) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 14966931530) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973575) (lf 3211609) (lf 9003074085033454960744) (lf 1140973575)) (node (lf 129754989961356) (lf 16912449571) (lf 129754989961356) (lf 129754989961356)) (node (lf 117112149942421) (lf 117659421818926) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852679219) (lf 1044953867785855064) (lf 7852679219) (lf 7852679219))) (node (node (lf 117108257235091) (lf 105564055560256) (lf 117108257235091) (lf 117108257235091)) (node (lf 67623924949035) (lf 9664004112) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101288661) (lf 131956428636256) (lf 15101288661) (lf 15101288661)) (node (lf 16980598971) (lf 1098959680723779604) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 864780749122306076) (lf 12550627467) (lf 12550627467)) (node (lf 1459221260487139394) (lf 8855401009271242670104) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7852597349) (lf 12819005460) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 1099008059235991588) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 8707709970787567370278) (lf 1204359)) (node (lf 103914386137229) (lf 107214597963816) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035945575395639430) (lf 100066027552796) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 122608700391460) (lf 7047274535) (lf 7047274535))) (node (node (lf 83572548509828) (lf 3350935) (lf 129756868477016) (lf 83572548509828)) (node (lf 30239724216359) (lf 1080963977066709046) (lf 30239724216359) (lf 30239724216359)) (node (lf 132505178595473) (lf 123153356161064) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980484269) (lf 1004417078058942514) (lf 16980484269) (lf 16980484269))) (node (node (lf 10035172900632860393480) (lf 3178861) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 32439284424723) (lf 981901280086278228) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038939215052822) (lf 864793391090106426) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867093) (lf 882780298319003656) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282175639) (lf 927831143100301328) (lf 12282175639) (lf 12282175639)) (node (lf 1423205656265465914) (lf 7822347307946563190800) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 778331) (lf 1080987063925211232) (lf 778331) (lf 778331)) (node (lf 141304224653501) (lf 7674728321559367811092) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 118758665027626) (lf 4630618117)) (node (lf 1564833) (lf 13087211560) (lf 1564833) (lf 1564833)) (node (lf 1663173) (lf 8855392004271011168284) (lf 1663173) (lf 1663173)) (node (lf 62129454243881) (lf 1004406082137194534) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624369291) (lf 3227975) (lf 9002920942854914785348) (lf 13624369291)) (node (lf 57727112224777) (lf 1080966176089964602) (lf 57727112224777) (lf 57727112224777)) (node (lf 118211795902611) (lf 927847087897952320) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911055) (lf 1062972120760156228) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422724115) (lf 3342709) (lf 3422724115) (lf 3422724115)) (node (lf 16443138197) (lf 1080983768276009050) (lf 16443138197) (lf 16443138197)) (node (lf 53332287348761) (lf 138551351017536) (lf 53332287348761) (lf 53332287348761)) (node (lf 7986896951) (lf 7748515291257270468616) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893333) (lf 107212584583192) (lf 10268893333) (lf 10268893333)) (node (lf 16980091037) (lf 819749700382408728) (lf 16980091037) (lf 16980091037)) (node (lf 17248821457) (lf 9127583752) (lf 17248821457) (lf 17248821457)) (node (lf 2105595) (lf 846767993437601828) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 115461338054716) (lf 2617368583)) (node (lf 6509830173) (lf 119858311487578) (lf 6509830173) (lf 6509830173)) (node (lf 1062963874826322060) (lf 138550008840232) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7449976939) (lf 1099000916034355242) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 3342673) (lf 9003074066341757288518) (lf 95117487743109)) (node (lf 8633859947400709554314) (lf 13826023502) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327403610181) (lf 1135023665873649748) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192074449) (lf 1099000918181838922) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15944596496403) (lf 3359103) (lf 15944596496403) (lf 15944596496403)) (node (lf 16577388711) (lf 5756068777307456864272) (lf 16577388711) (lf 16577388711)) (node (lf 1794139) (lf 131955623329876) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417176) (lf 114358605185036) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 3959660571) (lf 1008913529116033048) (lf 3959660571) (lf 3959660571)) (node (lf 17248559293) (lf 864774699392434200) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 9396019212) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 936852081955274788) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13745036271623) (lf 3162419) (lf 129755660517446) (lf 13745036271623)) (node (lf 15101075617) (lf 1008913530592428078) (lf 15101075617) (lf 15101075617)) (node (lf 8781650092566125265038) (lf 1135012667535654952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1639371844329750628) (lf 14966980688) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5301723147) (lf 3490139) (lf 5301723147) (lf 5301723147)) (node (lf 61026049810447) (lf 954876383787122766) (lf 61026049810447) (lf 61026049810447)) (node (lf 14564368533) (lf 11677925422) (lf 14564368533) (lf 14564368533)) (node (lf 8255332403) (lf 1099000919121363032) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268876933) (lf 117658683621443) (lf 10268876933) (lf 10268876933)) (node (lf 103916399583387) (lf 864785696119324688) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980336853) (lf 138554572243056) (lf 16980336853) (lf 16980336853)) (node (lf 2072701) (lf 9002758786880050085908) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 954852741669879836) (lf 1286173) (lf 1286173)) (node (lf 11953940565910645915652) (lf 94568469299228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 1004410478975811604) (lf 7315693637) (lf 7315693637)) (node (lf 3162371) (lf 8707628905994274553894) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p33975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3df67be84dd09b23e8a7becfb309ca431a265c3f309953dee7bd8f7d09ca40827bdc4dd09b23dea90fc3d1021244c290ec25d072a486e0ef8206a193139426e90c8a43307e40828254a42f1f9c2d09213095a23e447d896112ae2414476873f0452147290ac6090cad210e4568842a40709ac901521383d21dbc2568566a4231ddc1c545b78b3a16da203c04b080d483e2d485a50aa948363168656a4171ad435985f0a41324244a3c949128d481e2ce825f0b65433e31686529f4f3e9c86784d7219532e61f2804302de21841fe44cb8e26132a60dccb9183548160f680d9044d40d63f886970f5140962d4880b23ea1d242984f7f9efe40d426d9024a13741dc7cb84db2135132e0ac84ca97bf2fbc0418b9a97af2f7c1ca8bd6a40716743f785b3231e0f6a900c3f10cee17c265cccc7072a32e28ffc5e100460ad21c6c3cd071921de44f8876a3fb053c26651fb8036008c04a51f9a3e247d28fbc5a90b4a155a8fac06d056947ce2d385a9098d47c631a86310fb10c8e1458322a3df0fcc0a784caa3db1ddc1c651eb87e6132a40bc903102d447e02481cf013542fe1f7862b083942f685e90bf08c6431243cc28d0c5a0ac2408d11f10f11bee07c83088c47188c37d834d0ba20aa4408891a871f0f341c751e98cee030417051e784de038c099431987a20c628f2c31523c71b0435e85f087f30f941fc51e18512029416651df8a8214fc6bc51dd8bf20ff28edc7df0f1547660d0852e901b0fa4334880d23a90ffe01f83fea3af08e412181daa3ab0a2405882cc87ff17fc1ff51d38bfe19941f28289014a00fc166886f07fd22de48188b6a207050402084dd229221c68a0816e9063240c4184861917220ce44f8832904b17742ef877c901718dc881473f8a8616ca0cbc48b04d21fac2ce86a7079203e41b7890512162584499884510f2257c4128931239e0c2409081230daa1b5c162861f00b6029401986650bea0b3443a887112062504405891510c200442e882a9032e1cfc11b87bd03ba1d8c1c751d18ff609fc1f051cf8d4e0f2407c8306925b25544ab892ca39b042409943b98772472e3fa83e087b31f8c1ec51c98b3a1fac24585b4a38f09ec1f051c587ca17fc1fd5167814a459a892c5fd2249470e8938850a3831bdc271813f02de0c8c8dfc137105546f61f785ab0b5210822e1c7fb0b8546ee0da84e302dd21fe05882ca826f253c43f4131826e08f409850d39f0e06d483845c38b4a09fc2e14fe99fd2181430090d29fd33fa42fe8feaa3733f3415c9004a18746dc861860321d946de2fe85ff218946d60ac84ce86a70f1c1a951b380720fec04391b1902622c28c5c3c3231546be01c83faa35b0fbc0398115084146ae1ab9102a35322848d3c96110f146967b682b91ef1468e2ce85b5040a4686483883d92ae20f23b9d11f11991dc63b987710be1467e13d919d821204d28cdcfd320160ae479a42b3851a0aca881c28d2205466613d8136a32f07842b451958d4e1b5a8c9c6a7053e0c2223ec5ab022a11f28c8c59d04d6462c2da918f91522436487890ca31b09ec09a518b84d60f728c4c3c7053e1a9c184823306a9461e0268149005d46163b781e906f1460e2d383cd0ef61f628c0c10922ff09ec09751638ba2458c341517d89ca04fc0b842998bf60a628bdc62500ce104a8bcc29722ef02248bac853102725444095173825602628b8c6b90dd945be02e81ad011545b62e3916b924621528b4c2bf052d459e019811d019d45962e89163923e253c4895161850a00f414d515f8d9a4576331867ea2b70a1414d482f8cca19fa404c8b5101220bc0b8420b81e2082c10a8254a2b30fec34191579166248e4a08922a2ab086409480f0a2a31e1c393486fa2a221ba8a9c80912761c9a461c8c322a3253c457514f8c06010c27283fea29b1b8436d87d8a29713740a08170a293181414d51478e9a06ac297514584be08dc2d9884512c224128a1c1712283215c89fc929105d44f611b88fb12ae211a89dc1950e7644e60dd875f226f20dc487894aa26b125c899c6b70dd944c635c8318a25f0f1c0c9873d06aa22263af86f1911225844a1409f816e03c204ec09f00260272342c5a50b851a06316835d00ea0ad22e3c6850b8e1a02375c6eb0f861bc2896c6630d05052e2e5864c8293052c0a48254a25721fc4a7893888fb1b0c23e512987a20c5a88ec5ab0d861202004c00900064472432c5ab08f920464088864a23f258449548bb929e230a400c8011175001e0038005223d449e4a7886e917b22f446251258f0e1a0a891c1a104a9239640488e4a2430024000891d8c3a1042401c8031239447e1b886f70649220e4048882917b200c45e511d8cc610b2471c8c71282238a406c42d101a21d288dc6832233230c4a7891e91931f7c36b485f92a2217a189c3d10625203640688c8a22f1f943ad51158a06444a42ec94f10b9444e1f68406910322044a08870a223242c887c933104944360d281a9005d442e0d381a3005d44260ce819b005d0f861e583e0a20f03e409151058dda1824377510380f20ad2880c5a7092e10c423e50ff912225844a943db87860f6a14bc285052d43f63e387bf03de0e3287dd0650d9a418a87cc7c70f8a3d26038807504a93c1687c8f05006600dc7a44f05a1f23c4401e8f04a1f300d401d80411e0d) (ReplayFast.packedGroup 6 0x4248f352c1847a092c0ed52bf80da0aca95ed2670b694aee31682b2a4e71adc08586ef220a49cc23f52b98d4a11aa95bc7650ad14ad63009245256745ac34152b1886211f2957c9350dad4ab60b382069073039c09946d990722402369c6d90f5a1b4a955c25d25531fb41ed52a7904e22a2952c10922514a8e3f783daa343468410452a1821249ea94fc7ef07b6463c2da529d81f611aa94dc0fb24c14a663058656a52f24c436b5295a44e1ca249bc8ab126d4a4e03392918ffe22ba947d27f0b6d4a3641b88a8a517495c04c528983c21d94943c4ad0acd4a162bc84c6a5071a9436b52818b6a49fe4868934a4fb0424167927b8d7244a293cc6c3225149de3588308a4eb1834939c62b0cad49c67be909aa4df3cdc79784df1e79494609192510dad49b6887883ea4d71d942b352699276257a933c78d24cb24ec4835263a39249868888122a4bf0af47ec525d890616d2426c8b7109921de43b884ea4b7245c4825259901e241292bc06900d6095292ac2371235494e09086d524a320a449b524f8d6e11fa926c01d0129492e30192288ba324a42e852498d6e1b9a918c7651291486607d8122a42f3f343018fdca4271f842d951f989b23e1a8f2c69922e147760219228a3831ae418a51bb86f646ce44c8910a35f3cec2ff8f2ea347031409851978f1617f43c64197879a065a188c3d10621082e026820aa28b16748a2515987ca456218bc28d062d40961469024a3231cec90b4623850e188a8bec3d123c945ce14691f8a2ab0a2c8e0514984be468a89dc3e52365441e2a0913a9f4f3df47d35103806a46ea39fc7e70e7d25a6302915092cf0f0c8c84965879a48c24b1c5a7243125862cf921292af00e48ee480d8162203237dc3c90df50f661e183d892ab0a14881495187ca46ba43fc66910fd253e3fc86ec9293167c8cb491d87ce24724a0c041229124ce302915a85330a1414c490f808e4552481c04322f923fe023917286430a2c1904293850a0a4a1eec3c307b90c1e1e48306859b0a2416642cb85120b2a456c267220d16d62ce85b4881b0f9c206441387ce104a1aac3c706a90aa614382a8854f0a1c15342a5850e0a92184c3c906110c0e1e48302885b0fa4216430587920c1214ac28505290c96145832487af0f0c1eb43d587860f521fdc3e507f50fde1f283f6896b0fac25a440f87ce103a208c3e7082112e61f584b88acb167c2b245698b3e15a2235c5a308d521264568848915722b44554899915a2262447c8ad111d21f6456887c907322b441c4829915a20a211bc90f046d2106487884091a7243c469489f921e23fa413c90f104d20de48788368023227c008489d913e227242dc89f10b5208644f88209033227c40c4887913e221a46ec90311b9207e481881e91cf240c4734931926624c2468c93311a121ae499886a91df2524477493b92ae255247dc95711f5224e4ab8892922f258448b480f92c2203a47cc96111f123ae4b088ea919b2584466489192c22242494c9291275226e494889a91b7250446d48c79282231a40ec941103923de4a888f691b3254446c4913929e244a3ffc94f0ffd23864a788e08f7b25a43de495f92c61ef248dc9670f7924664b287bc922f257c3de45d1922e174248ac9150ba1244e48985d0909f246c2e8484d9232174211bc84d046d212e42582369093213c11b4845909208da407c845046d00464078010900f201c0084805900a00423ffc7ff00210a6e14285fd05350de61e2837886f70f141bd45678b3e159a28dc5a10a3514762d0851c8a3f168428f446d8b4611b2215c3e9085510be1f4842e88530fa421444b787d612da2d9c59d0b6516be2ce85ae8b6316742d84fb384d63eca908c3cd2421101e1f68406a3eb0a348fa51d98b524762900c28f240147b61e691eca3fb0fcc8fe51ab8c6e46aa8e4c2692391462e3f7918aa3ab19a48ea524784f647328dac7132369453e1f2914ea48b18048b05185878a46128bdc3e722f544c61e89130a22b183488a431587a20c5218dc3d1063512062d5848085b70a3c16d42df851e0b7a16ec28f05b910de1f8843688f716ac23d44798b5611e223fc5ab08fd0d8e1e78362898f0fcc2634391879a0e421c5c3cd07150e261e68388856b0a3415a42b1851a0ac215bc28d056d0b8614782e0899f0fcc26744c987e61322157c28d055d107e1f7841e8a6716a429945318b5214c2297c5a90a5d0cd6148833485c70a3c171441d87de107220cc3ef0831106e1f7841a899b0fcc266452b8b5214aa296c5a90a59440635b91008aeb169c2ba442187de10828f9c3f323e547a614791e8a3ff17bc8ff43b984e20ee28a3c5a9228d1a061468680a4871ae43775241826a48fe03882b2a47b06dc91dc909106b252441a4317855e0ad43188316908f211c11b523980860ff291bc171246b21841fe4869929221a2812c1a1204a076a479c90f11e5222e4a4888aa25744ac19152338d721ba2918c2cf071148be13a8134a45b07bc113522b81063cb2914c72507fa489e45b893c9eff04fc65c4f7b9ef63dfa433d1a710cd489613883e0a44709dc1f05221906224f2188c7d906220952210c0790c6e1082863c111021a00ba1fec3e507f940862f0802305653ece2ce87ef0b653e863f7854502ce481c8d0921c9efb3df426a84e309be3e827d1c3952405)) (q (ReplayFast.packedGroup 6 0xdac683924701ca039c5d553318c0e0ff2683d24701ce341a964c1df07324cc292ec399259143e68ff827b07c20a3c08483cb21f207740f98209005e20f4036890724ba467a683cd0719ad4cc699893009a0f4d2c2a493d90fc2099413d8109248e02dc9f1829d058a0d949f493eb01ce4f9c17083930bba47d48cf84830b6e24144488c1f2602341a9f5c27b0212491c05b93e3061a4b4c1d093e6a777491c05b9335075e4eea9f4c54904ca064c9e7888d121a20dc2db81bb090601f48cf46cf9212242c4a389310d9e1d7a9f3d24701c209ec1f08109248e02dc9f1836523fe0a3c1e590f927ce07cc017806d27951b3e3db86cea7cf09ec0849247016e4f8c1b282e10bba47d49e5c453233d4d2e0729246a1f347fc3e287bf21f2095415a934b27954f669f393d8911f223c48853e7a48e02dc9db827b0fb61fac3f383e1075e4eec6d153d984f6042492380b727c60a741b293d8a7c70c643e183e107420ebc97653d9a48e02dc147810904f64f8c1f087bf0f860c648ff93d9233e011c03691f5005e17749f282e103e60cb41c653e581ce491a9ecd3b727b14f8e92380b7276e04241d083af25da0b842ee91f5233e4f6624182651b0215242db890911164f3c68b5187816e0a3c8c353ad9af24eb46be51bb8a6a152429e852b17cd46868d085b297a32f045d58bd103be097c985876723754f3e0c993c38e7a0d52923d3cf248e4f0c3fd83df27b14d2e14782d726960e329f0c5410a8e36229ecd3d919a54f7e5f593dda3be359a9e2d3c517dd4f6e3b29360a7b3114417b53cfa48e46049e1836b279d4a0e3249282a7af06ac29953cf80fa120c1ef836508a24f3a977c26525dd4f5613281baa79f0bdc9e753d3a7a235ac2a48be6a7a314f429f8beea79f335c5e28caf279b064c9df53cb8bba0b829e4c1eb044d054e0ab815304a94f1e2a28d60a78b150c5f253c384f604248c093bd07c20e841d7836b06ca4f0c18c806d23ea1774170801501354f0e084830d25da4f0600a801d01354efe3f382650a924bba9ded12906261b041b291f4a7771fe499a83a127730b842ee85d50cde48ca9dbc3b323954ed635084550ba647d48cf52338cae48ca9d9c1ef0752089a9d8c3cd03de09529d7c54524054eb62428d54a7571b0c08a847ea7530dec9d3c89311454e9605b93a2a6b74d6c1fd53a38cde0b7a9d0c2df017602dc09952a384d64a8a9cfcd791736121c6aa536f84ce473c3f691a711420f72998d36f0411196e48b93308cb319642e9865aa223444409052538fd609a4929539d82220aac18c417782ee0604017484b909604820d8c2690b3a048c411910f101e242c0d885b6a737011c07852598b3a14fc0ca92590b6d4e6602d82a8a6ff1b0c9bf539786264e561258362a72719d417053918eca1e329c7c195046d4e360778226a70f09949c3538b835614c29c4c1a10a614e1e2a293858b6649943c55383911e1ef295ec7e125794e068638318a6ff045418c537d8466048a9bdc47d23d249e29bcc9050b694dde9b681baa6eb06643a1925483eb07d412a53738a9e14c29b8d2c704114dbe4208896a593077c3b392c904114db641a8844a6d717e41fd5369a58e1e2a9b3c04d01e14b3e9678208a4c3020c930536585a244a29b1c37b0ad2227c44b536183c2159a9afc63700f2107a981c3a3260549e608a9278a6bb208445c535b8c9e200c458535987fa3f329abc04924ae00ba9aad2650b654d4e1228134a6a320d445283dca69f1a5c376534d8a1a444a94fc26b253d4d2e0a8802e9e8b04140994f259e8a3c8415d8f24a693059c102534791f6241a9a2c08302454d0e1ed820926832104454533f81f60482972d2e507f9494e35280fb24a547963fb91e4a67b115c848533b8d6e4bda981d307059e0f8411c823d26054ce647589050b6d4cde1558333005d4cd63fc91c6900f06440c783231106201a97fc1df25fd4cce0f581ed005d4bfe1cc92fea39709ec8e5484ba21e212a467c8fb119d4cc649586d4a65f16dc91d81bca65b2084493532b8fc60e5c96a53298e8a1f62386c70d0fb14c9e13893258ff20f82991c6b1060d4c86327931f9006214a98ec8510dee244a98dc7c306314c664549317921a16da98ac03f01a14c4e3ff885122b54c460ef839504114c3e1cd83d8a61b096c985874187321d02985c7e10b694c263fa9222a60f0b3c3df87c3071e09149695305921624c48878905234e03e435391950df60af40915303a5a61f2c1c7530183be4bfe3b3837aa5fb19bc16e52fb8c26444a891c5a922454be63f192f4a5ef1fe437752f587b61e34979c93b11454bc648c88ef0a3d4a3e94786d4a5df16dc91d81baa4cf1fac93391c8a5a31fb496852ed86260c6435e82e0a5d7181c974c04507ee4b9e14b92e590b622e2971d1a710454a361ed928d03754b863bd857481bf059c0db40d581be035401752df8332147a96ec6990dd51d063b381df078a1f8412f859d120a241c448883d12760dec1bc820704121e343c59197014a199437b813f0cfe247c893813712260b2c19187410d5e245a96dc275025d4b66245929ea53b1a9494e52d781f24b561ed92a702414b4e1679128a5a34aac49b86d4a59f23e441d52cd907a211a965c43708bd4b263c692c790862572962c2b9023d49b6104926d02414b0e17182f0a3cf) (q (ReplayFast.packedGroup 6 0x53666f68de329af0fcc8da54d586920c8aa69cde90842376aa68c06f0835533e3bd81fb071d4bd63f1876525e9374e33185ff1ba51bfe37f8767064953362ce871f0e7e48243ad54cb875647b2a64c4f5080d46fe09f86f702de46fc19254398bee50e2473c83111ce05bc2a084b4a98f019c15354c58c5a528aa24d245014e198ca2454c3a2864912a60c8e1105522164738884a97f216c92254bd8f9e1b9aa5dc4b5001a104aa5cd165288152de101914aa96b080c8a1915aa9670b7c2ee82b2819701fc06554b185e20bdc1d382e2a95f029c06754ad83ae071c12a54ab83e215d2a54c0a72949529e30e805d08215296331842c9b8f371c101893d1062452a8f0c66523c1528e1ab82b4a943187c9cc549f8c3a193aa4dc16f096a06b4a4d549d906605baa4dc5110ab121c64389244a9331cbc3d454978e9a4f5a88dc0a70cc6446c2164f0b807a00dc7855489828e0c94a44915aa92b01041b8813f059a21cc893888310a20c942e4915a90bf217c4295331808a4cc2a49c3990e4d52463f483db110e1d6aa47c4d125c9523630286f7052e522e1919489826e2142a43d30f101e2282a42d2b3052d4d0e12e9342a907181c022915aa903514448d547f9c2a511c7345479836a022aa26c607008a0fea972c607008a4b92a1dc6650d05221e455894c909f0c94443884ea86b1fa41ee4cbb873632ea054c67905dd017e14380a900be0042995c5e50e6939ee37b8e7aa2a3099c99551218b9a0c8a73dc3232876221271cc85d054d374e1fe91570cfd373602d82b92769372e1e783cb03b20db26e3c4dd0dea454236cc6d90375370e30e805d0c9a022424484109b6f45ac33f40099c7251346db80091cdd36dea3c8e151c720afc6e14009a8f2371c0048e150bf60a5c42988031b9636dc2258e7a9b971874366864c9b8f3a3422b8db79cd200246db4dc3a7ee36f26dbce1528f217eca1a8e1528f217ec8ad48bd857e0a62004ce15006e00f40228e3900124fdc45e845b1b85002671c93f71c2a00dc01e804528f238e4a268dc31b6e371c6e9844f088637340048dca917b4fdc6db400386e2000a004c463001222f4890547d8c3a1932996c0d1265a44b2a3dc8bd085921d643a881f282951e67448e39079e0f4443c5477a2ea4f9aa3ac70723d551ce3058501222551c61e683d128df0bdc176866f05c551b6a1a829690df21bc1fd546ba24e0b32a25c3cd079e0f4416e944b05b551a640b945e908b222c42248d191a223c2a33c1470ffd44de89b81b6a8cb183c3d18734a8c722d437b89290e4951862728f7ea8bf0174045545d816e0b8aa2dc0a5019d516633b80c105c5515e01b8298a8ab199448954538cd210b298bd3171119513e2a48d9491cb17dca2748c191ca2302990c5fb26420a62a28c5a3020608daa07c13f281d513e37b9438a89b0f3c1e8863700f20adaa25c5dd003a0adaa24c85110b2215445d881f124610b406784890cfd511e3038045286d51169a08206a88717ec02284d325cb4b948ad54418d9a19faa1fc06f083d50f60588669085d50ee45b83fca8731d542718724a86f456ca1ac859116e0feaa19c88d106e06daa18c81f01a150be42b89290e4150b622c8226a8570ef41df8c12a8531c1c39a54278fba44baa12c3cd079e508e0ac8713066944560289114a8430a4c440d413019d000e0018005059a2204192541f90fa1ef2a0ec49f026933b63c38ceca8370f341e892fca44348840b7541982de48843925417894a04caa0ac0a501a1504e40e8854a69b01449a654118c1a444aa07c16f22820a62a06c61d00ba104aa05c04102de450414b51ef8a4247baa04c5210c56107aa03c701028e12d2a02c6130a02101a9a6c6132699500e8ad8725280324a442b450d8a1a4ffe0289112a7fb184c20353fb8dee1c929fcc60d080d4fde1e783d127eb01b415753f38d4e1b529f8c49f249d2eae2a08baaa7df0f143b38916a71b08f4122938ca5ab1fb413392d4a7db22ac3de4d539aa64fb46a88489172d4fb62458485171d354e5cc8d53090e35da9f5c28f051a0c52388c4c50a651c36388870ca7d31d9c3c65365805e431c9b253e780820a4a9f2c25b04114f8e13e84a70fee1a129ecc82b02dd4f2e1218574a77b06840ed53bb8f821f3c37453b581164e168ba8296a67f1f849c252a7820a041c017524783da07ac8cfc093012200ba87cd2a707b9341e0ef876706f12ff63a5836297a30ed41f04bcd84d2121c99f4bc18e8606641aa46cb8212491c36593bd27952eae0ca873b0a391b2e92380e70d96334c13d8109248e02dc9f191d107420d9417085dd23ea128c8cf46cba48e341c1b586cb17552efe42d884e9757039c5da46cb975609ec0849247016e4f8c1b2836b1a0e4edc9da8bcd27ca2f041d08bf10fd6097c2ce80b7018a2efc5e783c70e7a192407090f90f0e1e0c3ac894b1286243448b86cb26152f060ff80b7058a0b842ee91f5233e120c5f88bc107322f425eac31d0e2e0d1a5e6cbab04be0dac68393bb058a491c06293b717fa2f3498192c917a92f361b593bb1a0e2f329dacbab04be0dac13d8d072776042492380b727c60c3406293b7276a2fec5fe87e724ba2f549698bcca76b491c073827b0212491c05b93e306ca0dac68393bb276e19649ec866f27694f668518649179d4d2e3248bee9757) (ReplayFast.packedGroup 6 0x6b42ad4bf389d65372320c4dd0e49186e0368367013517160d6809a89f3187430f861709f23b24320951b1cfe390c30d8e910b8a544c6fc461b83b2012ca7045c58c3a187c5f9951509f23b24320951b1b16186c30c85c50b9a16a42cd85a7006a382c8b4885110b2215c4708831125236a4a7e94409b53050426e84b502de12dc3928727032a1d4c3b292f097e71904a8d861d0c3e13e4764888d8a02483a320c61d0c3e2fcc32084d109ca136ca8a94dd288119065f9861d0c3e13e430d85c50b9a16a42d586412a2a36a421094f71d22223419d8e3c9b532fcc02185c50c3a187c27c86412a2a0ff445781370c36173430b8e431b5247d4748888d06763a6a446c04307fa22bc47081371d9216942d4813f19720c8c0d681af06aa155c44684eb11e6510428f84b49b530d241ab8e9b027e0c8a320cbf3008619047054d8b8b5216ac6d784211b5119062e285cd0c812fce30e861f09f23b242e285cd1bf2382ca838dfb008a5104a8a84d90c8348a41fe864125cd24f6a00829689f3187430f945709f2545449e951b1c02382a49ecd8b0c3a187c27c95150eaa515c49e8df91c162fcc0c181cd192a0afc7484bf38a122fca49ecd8b0c3a187c27c95150eaa14d4a2b861702ba24f46e484ef17e53726127824103b60d9ca7b91f51c8524f66c5861d0c3e13e4a8a875528ae17142e68725127a20c4a208e0b0282510a6c5c61d0c3e185c6c581b51b923a44a7b8e4300da528a6c5c61f0c3a13e4a2b8d8b2a2a37e47058e010a12546a700c7550b8a1734a2a4dc98c3a187c27c95150eaa515c2e285cd0e4a24e409b8617036a3a44a7b8e431d3647d409f94d489f3515c30e861f0b8a173430b85a90b4e38a4a2083f3236a13e4a6e84f50e0e3804a8d84cf008604e400f83fd197246f445781b51c86372474d81371d4d510e020816e9c53510c25594570c3a187c2e285cd0c2e093c124834506760d0c7058e0102b601040a08e2902de20ac89f813710ae0a5c15f8e9129ee390c74d8ea7a9aa47d2714c04107da1f5412981b51d2253dc0258e431d4e0a3403692bf296a00bc71480b72251510ea8d94431c15515e30e861f09a251b4a8a94dd28ae5104269951aa8db187430f84d509c65104a958df8a8af134430e861f0c765374a2084d7011211647145455808a48a2a20c5a90b5639242108ec69d2316a42d58dc9084236e273fc5a90b56106272ac2bf28ad38a62d485ab29a5382e2d485ab2a51381e05b82de9bf7074428291f69bab0114a3644f989f2537a673c3451bf1338e70394d71bf522f6400917a8c9b0a242fa94548a17051c380884e8113142c2228088896313c4a6e4089896202242858e8b29ea384433285f5087e387c01f83fb1166248c21d94411c5112c671980898a163a2ca9c8e550962382c04485a90b56187c30e952e811300f42fd864d1baa54c415f88bd10b2205c45b808912a2047475f84391dcd19362d585fb007a1694671829710b2214c40f88b71006516c1fd864d02323afc36384391d21338e15d95171c9d12c66fc8e550a1653d4a9c8e8b018a1f543e286e905e212c4a958e8289630a142fd84b129de39c2258c6650c3a12c421d8e7e89630fac2d485a70d9a52e467184b119cd395628594f51ca954e601e8e8b0bf654fc45c83fb2a7154feaa08e8aaa73142c2208e6c9d23354c773450b9bf23864aa1803d1d1617ec1428e771d22491433180a72a5654e426885090a1654faaa1c03d1d1617ec22b8e6d07f622e4aa0c85b22c15436231950caa7f0fa44288859116e0ff475b8ec12a361bd4489553d8bea3baca8a915fa2be118c48f953b917652a2a9cc5a50b4e216442a881f12460344341953783fe54d63bf8598aa67187c02d82bd054d54c62d485ab00ba016ca97cecb0842393aa96c66f05c154ae27994deaa53187c30e8e0f084238824abc3eb09b2255aa93c82101a1549613595238fde0f748c78fb2aa4316942d481d90ab538062d485ab0c3e18746fa84211c01547e2d485a729fb13a4a7e551d802e444aa89c5032a2552ee2e785cb2975546e2d485ab0c3e187472084211d55546615d82989d9316a42d58e4b08423b22a8bc049039a5382a8ac5a90b5639442108eceaa2707448fb55118c22444aa87c66f0d414f8693f86d4a2c317ec8b0480990120fe26c7c9471231362e9f085a50b52362c29f8d8ea7c316942d4854927c1543603386250821542e40288c72951542613293018fce16cc904875e8dff01843ff405f8dee20cc30183e5120604fc393872504b2078437f83250646159c1cc819311fa2404445889910924f3c02f9300aa0f13b4a6f544f8b4a16a42d38541289d541637b8726aa0713fc8fb5501827232e2a7fc05b0ffd53f626491f3002e175c88954fb89ea5372a7cc6130a024ffaa7bc5a90b5653428a9d153116913de27b94dea9eb169c2d594f3818219dc21b549d808652748a74101803a03c207fc0ff02021ffaa78c5a90b4e535aa77c5a90b4e16ac20c841b0bba007421b549da93a22e2991c1032645207625286ee902b021c066881d102953b63f686a504ce122494bd29707b953ae3f5848b239253a693f86d6a9cf1fb41eb5297a52e229a979d2f30f1553969c2808ea9c7060c0ed53dd8b4a16a42a493dca9c301b404d54df8b52169ca6d54dd8e0e47caa6dc14f0991)))) (q (q (ReplayFast.packedGroup 6 0x371a987c041281d494e2449252a5e31f849c352d784ce4b5a8c8c53d232145ce9fb9172a5cf137c7384db184d236c2286c53d0a194b6601e8296a473010414b52298bf248e28f7c03f07f944b62ff912ca37b0ecca1551bb879251428dac549278d464e13492d88e7f167439f51898792464a4ecc74d13b12fce2688bf2a2df0af4a5051698c265322785c0451e151c463a287109a0f0e64683515f89da47ba8a1c25d261d44f612f930a87ff0f941ff487f851221fa4a0c285128144ae39e91889dff0ba49d24eed82164fc2764c239048a04ca753cea71d922b141ca8a149d930e5c1cd89f29d4f2aa456c839913ed3a462fc89509cff029433282ca9ce3180c1fe40cb87d2029c06587fe9cbf4bb416d4e518e9a4e2a727c6270c521f62725c7ff10a20a4a5e8c27117a1391e2a194cc86a71cf41a94e43859e533a720cd6f172a121c6a746718ce210da71fc5950b0a133271ec62f083938ee03982549c6f4234714cf37023a3d82705c3d523521bea6fdc61f054d021615c9385010937be00482b91b79376e2d5810b04a9374613181b693b34f5c0d584eb0a61275e4eb89d90be12d7e12e826704c62d7a59acb350a7e2d326e7c59d0b4236626e4c3b7239536e635d85f09b671f2c4324db181f2122c88891c892cf1fbc4b3446d81f61224352846c9b5f02dc17041f584ea258c8cf85a703e9369613e84a7026520e624c810b04f620e2673c6a529d52fce26b84e309c23b04a6e8eb6911b07844464ba38a6e25849a385b0939f097c103488d84be082240cc25d26211f4648888ab23151bf676f94f51cbd145637b83228a1b1f9c1329339175503fe6d4863b111a03fc28a850d1bde022440987d50f8a16ac31d8507087e115c2258edb1df61b9c37e8ee28a1b145407f94fb1b521f543e285ab0c7614346f680890a0e10fc22b844b10263b5c77886e71dc21bf623186cd1b09143607f86130a1a36a407f85130b5237e440985071ab1145622c80ff81fe339a205c513280d0cfe10f80b705ca4d9a07fc33b01fe39b440985f9197204e419f8141027e3a8219fc5a90b4e1c1c26740ff867e03fc03685a90b4e102c38384cf002e1712205c5151b52102c2898e82881716942d48d670b5215246b540ff896203fc0ae888d0482093c0ed8da91cda204c2fc804307fa22c440188af11c220042d285a90a2a06d46e785130282102c6b34515911a3a1a205c265081213e42cd87d1237606d429f864b1b9e369420684b50d4a12143f586f90dfa245c9bc40ff82ba2234120824f03b636a473688130bf2010c1fe88b9103220cc45785a50b52169c2d58be717d22f8c5f589cf174603fc0a093d11dd903fe20583e70b3605ac07f87ff04be078421385151b66374477680870a2e121c063884a8a2b166c28a85131b6244f42b24ba38b4e16a43839501099d250e0209143052d22365d1888d1cd923ae475894297472e8c5f98e82974737ec6fc81411bf637e402185f910260ff445c88330b4a16a40b781ad09fa155a27bcd851b1a121c5d1433f867e392c27b8df90c9b0744a8144f789ee204c6d78e410bf238a419f8e4b197206b48fb44f79b72393c4098da91b5e390470585f907fa22bc27b8e49067e392c27e8e510dea193472288b9106622ec09b87d504a611742288ddb1c8e52dc05384631c7e10b432e86691c6e0b9c6e4831905b93726714836f06fa0c9471e4db989ee39244098da91b5e390470585f907fa22bc19f8e4b09fa394437a864d1c8a0f9c27c866312260a14707464d9b520f9c27c94f5088a38dc3268e4e9b5f0cfc72584fb067e483c72544f790260cfc725951f1c8217e4a8f8e410b5238a42d28d8b19710cfe6d4824f0b4a16a4120863b0a6a0cfc72084f702ba36bc6dc81db036a2fac9e88be689ef16a42d580891bf2376c27b84431c9239142898d4d08c6113c723433f9b5213e42fc8e0b1b9237e47078285067e54ac724433f87ce144c26983fd115e200447094bb12261bd43808e51067e38f26e4ce0b0bf20fd46d485350b52057440983fd115e22d447089291c5237247248513096a35643808e3d0676143a6e4c5a90b4e0fcc8da84b11b9138a62d485a7028204fc72494d71c79382e0228e0e9b9338f44728e509b5f012c4098da90a6a16a46e48daf1ac235ac27785131c91372630985072225371609f86f7225623926d7ce510eaa392a409c4d11b9253746d780410bf6204c6d485a50b52382c71d8eb71b8a135c15f91691c523ae271dc4d129ba01042fd85a50b52138426d8eed1b9e0afc8b48e2990b2155c40b916e9c1713446e494dd1c16138426d8e011dd9382e2688dc929ba204c75b84d71d7238062d285a903b2155a6e4c8131cda13442d285a909ca13842aa8efe9b5f204c6d78e1f09ca38d26d7cdaf09a253747154daf9026136c70f481389a2204c2eb861323e636bc71a84dd1c5536be6d4881309a2175c8f986130c22116421f844b1b5e13746e4481389a2101c4094dc99dbe37c4a9e8f029b5f17ec6f68ed71dc2457c778481389a236a42d485a708b236bc26888131b9e135c9078dd09027057478284d1087e204c71584d7241e38b2409c05d07ce17ec15f8dc928be204c42991689b930afc2fd828509a206b40da8161052e21443ff91f71db6029c6f74dafaa3a13226d4c5a90b5639c42108e3a9b17) (ReplayFast.packedGroup 6 0x9f4085849d026534762f185e90d8930ae1f7962c984730ac68e83991a8d2fe60a7818a97ef0e5c611453f8a7e58bc5fb8bf8ac5f15242a08d9697ef14f45fb562d87e2570cb15c10b08f5546e3f4951aac53041c03d562783ee030ab12c7cb05ca0e34b0f5179806e45e2813c05d00b6409ab11c26b04be09945d656218a8e15046ac4be797ca2f9c29c8beeac3f19cc171561d84fa1a12b0dce5127a5586630595acac2f1834ad6561584de038c09756138c5e1062a5bc23b296d57fe2e995fea7bf13c426653d3a7a64f7ab08c3bd0e5640d2ac6d5992b19553e11d954eac1f2f7412c8c2aab2f4f149ef47098e12565ab06c28f05e1582e57a8aeb0a7a2b92b04c7e90fda35f2b03cd351a7a14e46994cf78a7a33dab02c0e70261580e179838d05c5580629e8d34abff175436255c38bc2570aafec7d70faa02ce05a80b304a957ee039841cabf3128c09854d5a7e25352afbc4a5245d57d605e8254abe714d49c48d7d0a7a35a2af8c53d0332578a9a9c23926a5565eacb850ea36b46d46bc55ef804a062aaf6c4bd0ab557ae1228390abd30a3c1488ad12a622aa25e7c23b179d43fe87f93e8abcf151c8d655e5831a0d8a92dc59d24b6481aaf1c1e12289578633982dcabbf241c116883d040957763ee82590a8e059c38f95c6a4d31d9493455db8e5657663e587c308ba1ea2aebc72b0e294e5e147828d05224e5aaeac7cf0356574ca4b83ef23c60a341488362aba71af436087cf07e6565c8f1828d06c557465288a4f0be1573e010841c8de31bc4a4455cd8c7652221ecc25d07360f6444395a8ab97177c2f286c4a35b059c131839b07b222944548835108246b2ae4ce3d0a65571e0c9873d226d57160fb82deaa9f092c09a4bcf849604ca5e3c4bd0a5d1eae3d58bcf2a9e33a23d5c7ab178e336aac8c1932b21570e2f386c4ab831074a4b55bfa47616caadec2651c8d56ee0f783a92b730c9c1c655b78ce6381aadad2090eb946b68d681b6ab671f2c3e183bf0f5156c69f787670732254c3c555af8b424a243b288fb12bd56b631386509b731afc6dc47618a9e1d82ad5c32f071956a63ee871f0eb5569eacc85f0ab4b333c66b85391999568e66b8bc50a8e3332ad0c7cb0f9e12f4396871494bb0fcc1f78a5d292e291aacfc3410f515676026818aab3714bc29581a9083956661f983ef0a55565e14883f30e2617c2acaccd3090a332a5e3c7ab2a9e2f1a4e1c9c1138617c2536ca6b14da17c2532ca6314ca17c2ac9c047013556462a2826502ce48f4903558f851e0a34a2a558da21a14c23d5c5470a862f2a3b0c4bd23b11d763b087ab0eb9562e0f884ccab131c7c3c5537383424dcaab1c5312ac614aaac3c0bb05bd561625286eaab0709940c99574a58f4b1c1035581832a4a329aad35527d155ee2ad957b0ab9250e0a08942aaff13a4299557d873630620dec167037955ee25d9496a4834afc92052f184ca391c38f87b125e144de89b875aaaf312843755577804a007c08b5575a47a16c2ab9c1ab06c555c61d89326aadf066428e54bba9764bb2ab6c083279955ae132826116f5328e3f38ca2aad301bc23d5567864e0d1aab2c39b2405558e0d284cca5df064c9775561864e532caafc24306c50d4e0c98352aabb2ffc1ca8c4ca62f1f9c98b451f8e76147a98bc265262d556e3f585b6aab3064c0db55578fd616ba98bd3cf0a924c5aaaac0e12215554e1c18254aaa3152469e554f8a8a152466e54e5806e53929b6d36d036d54f6399953ca2731cf40c99138aa9b1e0448b554b8aba12ec2ad554983f607cc2665177806e395402e91769c7338e442854c78c4a531a444c8891781338667094eea82723ec45153d184fa128c0994837807a516ca098296845307849b89390837b1d844a58837037306f411481b8a35b08b41034d9f89ca4b92210c421235a0c4a6cec41d02220c4a5fdd52f00f24f4229fcd9f17f614fc6ce55478aba156c2738532aa8b1fa4946554380ea0ad2946c263251954fe2518d38aa7b100430a54df816a537aa9cc4a31aed54c60fd8390aa5f01e415951b1a362023aa6ec07529b954a65f6951d9afa15246bb54bb821a52eaa8dc3db2a2b221c3af54c9848a5324189452580ee149420f53c5a36a4f12a89c73d03264952a83c68104a9540e04d950180da01ac1b154fd8fce09942a485b68203004c08054fb889e04d25e4cbcb0a7a2f22670c5490a823382a77cbcf19d214fc67254df841e03c2a6ec35d056953560ec81c30a614c661359318a49b005492654d38aa24e22a66c0351e3d53261bf80bd25d9530e1bf82e0a97702dc18954b9a47a16daa5bc24b025d4c663f79319254552d62dc84a8a4b71dbc92d54a3804a03c2a50c153099d526627e855ca9131cf43af546d80de42faa2bc1ef0719363e6c7875ea8ab04241895451989e317c1cb8c4ca88308e4122812ea85709bc113540f8086139437b924aa7e301bc20e53d78dee04fc19253d18d8638f2237c46f1c7945663319158a78f05c400780d0a74b04fc28a538b8f961f0ca4c53878bae174c1ab94a3003e0cd2042c0370109142e1f5850aa6b717e49ad53858e0252229bcc03d298521c601e8870a6cb4fac9b2532f84ca4cba92cc26524b14cde1489336a2b317fc8ac4e0b84ce382a99cc03f07f54c4601e94b49c8f1f747234dc78bfa)) (q (ReplayFast.packedGroup 6 0x3cc6461842c9ba73f8c7b784dd1fd5355625681671f5d095e12b86270cae355412b8fa121861f2c36f93530d7256dcb10954f0d8e189c9db80c50f9e17cc2eb938b0e5e18341c983bf088e588c959858d0b26160c7988531098e374c8da82752d15374e8388f372106428484f9095007213646e94f3182325a5c2ae91fd2c8213340d682750272490479852b384ae3e842eb86df0d6e189c3eb969b04fa09d42c985830aba59e2861c6272c7a195a7d0c65904ad3c96797926f25c922365f5896717b1206679b900f0d8b0ae47eb42579aaa561412b45ef868a076a12bc45304ad13163248d7884af11646aa85930b1a03949db86c5021248bc073958f0bde0eac7d086bd1b5e0e4c3608257098a553c062877f2cf617c439585832566223481e86651e4917be3e7958d0bde2b2a362c0e501ce35549a993b70f9656dcb10960f10320d0c61584c51a3a038406b82572a9e1f0c3eb87d50f9603146aa80e701ca56dc36291f12c5200bc09c93b70b1a046496893532c42583c40c85930b06111c959888d035a05d498e83372c463cc67989007227646e2362d3b70f964d4cb10960f1032347461585930b1a553c3bf86c50cba1e94792966b256609d491792a702ea430c0ed52b3a76e583c3e791b52a8e588c9d6909d21f7192466a50c38a6a480c6694f25a1223cd47e9908f21860afc9594819a0ba43ec66a4257898a035c07280e70b1a4d4c6aa93b70fae0fbc3178bfb2d3657ec71e825700422064b3a958c903318bc5fd8593018a1f2cae595b72c42583c2c196790a6a5a24792966b24060f549a08818898b1b0c2c680e701ca56dc2c180c5276e1f2c9a996212c1e5a9a198c5f1083e00bc19884c52789355634a8d54a5a33cd47e9908f1e4a401cb434d55ad461e9c6aa488da76e1a8c96896a72cd63144446826b2d1d5a9eaa793530fae376c12b8cbd111b0f544548841182a334c4468cd0a5a33cd47e9908f057e4b42b52d6011a794b4663b8c8b25a2301ab51c6272bb7182432a4d558cd619e49db87d70f961f543e186a30b1a1a7c34d80e501ae038422484552bb2576c9a9954f0e625a8cb528275245e041c08495871c7a30ac68e86c52c4200bc8f8817506ce076c29a928f1e4a4eb466a86491aaa41f42319084ad4b15748da9699251d5a8e35f95d0ad4314e46b3569f86da525c2ad569da0e64b947ec569baa9e4d4c09a8ddb2bf5021602d8084ad333cdc7eb82bf21395a5e2ae8555034214cab49c72f2d25588e6468c77180e588c63756958f961f0c3d4938b2d271cac9054be7872a2f9ab48cd3b12ce35da642cc8d191214f46424c7d993a480c63e4fc386da0cdcab94d559a6230bc6aa8d0b1a42097432483952c7d3c967e18f24ad1f34e46bc8d772d1e30da947cc8d18ee322c6408c890fd209ac947568f84ba1924b2f568d991a32242a48bb6ad170d040ed568998ee480c64450318d8257427d0caab13a22bac5718acb1f4227e27f7cc8d1906150c6444fc39fde0af415f8fc29fdf3fbc15c9030ad0f17ec8bc51b192a200e48d856799c7a59e400f84ccad0b039cb255293808613949254f319e7a3cac7898f291e663cbc7988f230516453c02183e901624a4a803c05d00b6401aa65d4cb2d070cec3d452b3a5660a52b40c7132c8150860529420acff010478a531d8bfe3fa281fd09f207e428484e8f6120f63f5c7c890510bea0a24332803b07ce187498e915aab1b1f2c3e187a927165632b3dc72f0c29583eb3d8cbc97632ec4b07567d8fd653a2b3dcc15072a32dab11c7e917cf077c9a145ef80360fbc2f78029188e2f9c575562187560e3aabfc55d2afe156ab07d6232c1d1d763f4875d07b9548e3eb87d502a613225f3d6772a4514ee5f396211ac214ec6b556798f9e18bcacd9612acef09ac1318bea903330dc40c8d248a531f5c3ea81530a52376cafe81fcaceb0eac97649cf83c2273ab35cd392cd634ea41bcf61213a3f5c81f85fb106d575e2c9855ca78b1f2c3e795d6a36b4f148da8beaace71fb41ee5671a0e237547eb566f8a624f4aa46c13f291949fe3f686d4a3f347e47c746d3a4fe1b4ab36c14d031559ae2428d30a51f121494756698fd64a3ab33c5491a71599612c9348acc71fb43685661886211eab2fc7ed0da224dc954555581ae5552ae2d2112b8a47b2696c4ff0ab9146e39d851a988b334c2a48bc49763588c131825d17613096622839707363092622cd2d072a3112b2ec0e708bd596e2ae84bf0ab559660ac850ea58f1d9c0ef92c70f19595e07393d0acab0cd41a35653859e0e9c177558d8e56478a8d9d13d23664bfa697c0e705ed311e29a958c984f311c1cb839b184d311e62383951a5d569e3b0854f2b4d5946121824b01864422b27c71f0a864cfab26c4871a61592e1de82f68ebb221c3ae56498d325832b23c28f05d90aa603382a899e7121c67956458fba15242d950ffa1fe4bfab21c72b068d5636ac693d2a1eb43d42dc90ec96d3098c12c8b68abbf09ac2db557592761e222d8c2650b62577caba56118f96584434b963d241559060ac84ccac7f1cf4a8d563d877a4e2a6eac6071ba958ee39e8b8484e709cc34256398cc6458ab1bc57d2c6b133c28751b5835a4f148da85471ab9589617783e1016e08e4b125633877605e4113563184ba546ab17c4a508bd58b61dd82f69a8f) (q (ReplayFast.packedGroup 6 0x5a0cb1585830a52476229fc0b504ae1af42c887c30c361af424e8257016a1b0c96887cb0f9e1ea41d983930cb23f0c9e9853f213a5a4484f86cd2d591af612b832f0c361b0c35e872f0e565aa46dc85b91855310e037809a8d7b02d430d87cb0f861ea4361825725a215ca2c4c2bb202515ce1d987cf0ae63f0c2c485588c37095c3e587d50f861f3cb4f861b0e62586435e836b03b20d9c9c491730b1a5afcb4896071fe635e49d689668d7b186c12b80b5188616469db961906760d0c39887cf06da1af4a80853b0136006400d958d25a2558494a85912d0d310e30d82570e6202d42ac93b70d7b1cac397836d035657549688c428c37186c35e827504ae164c20395ff08b2112c8e64ff39a3a150cb5046bd84ae012c3e587c3016a1ea41d9809b00da01acb3c461b816a095cb4f959f0f9e186c96895ff2b5a1af40ec93890b1a1f2c3e187a907665afcb488f970b2634766ae8d610a7a356235ec61b2bfe56b43e587c3016a1ea41d995e11a3a572cae1825725a20cdcb4f959f0f9e4f0435e8fc32cf20db40d1910b2c52011c29d903e8d7b163430d87cb0f8602d43d483b304ae4b443e785728c37095cb4f81090f961f0c05a87a904ae1f5c3ea861b04ea070c1b3825522e6532230dc2570f961f0c05a87a90756042430d86bd066e567c3ea93c105c24bb48b986592cf63fcc728903f2b4616249e94ff384ae01b419b83b321e216e413e8ff28c371f2c3ea87c3008e52ec30d91729f2f561463ec4df09c23e5a29fc53f2d2231f2947c45905ed40c609582f69843427c7ca90a320aa371485349378586223643488a486632ccc5a084ad164d02d634f80b4865f0064010809a816b0cbc361869b0cd61264615825725a21afc085858d2b425a8c3eb87a7111a09d404981c3012204cc6ed8449016a58ac5278330911b164c8da47a7a13a403c7eb82bb18a10cbe2cb858d0f9e568433c82572d3e22341b5938918420cbcb078936865f16343e782572d3e568444693891842582c3d38093039a09d434d866b206257641a38451088a0a44197832d23c6467c95393a12c4d40c63e5872b067657141c5828f23c5308634d82570f4e164c20387cb0f861f54446836722e61f3cb4f95a1271207341b585970b1a5a8c33586790b261a8c9478cd5203a583c818834709963084b3593ad2a4a19246ae90f321923ee2818c72b067640c4ae249378d461f3c642968f2be65a94135893724fd22369db858d2b42095cb4f836d1ca24f4c33c86a311195a7e0378e3c926f4eb43248936ad27070c12a449d893a58727d3cfd325ca41b27becfa71efa13842698fb6ad0f3f5c84e900f05765a1a80ed0b9203a0aec7f052959fae4274830900f05764a52b48cfd7213a0aec80755a18b1a5682b41c6bf287e58aaaebcc512ba7583c9f055a184ae0764aeb488d911a59acaaed52519a54b460368f40a1e31b0436193f103b21f2c3ea87c322e65374b4f855d0ab65684ae945739f86156a05fc0bf0ae607f245ec8bd115d3eee87884db1f754a56aae8c4e9fe747347a04f77a52a3fcc7bb529589b213947b951f98c06010c2729294a1374b448fc909aacef3d8c15d8f54a7c31b7483150219fa6423c15d900a8dbb3f2c15d900284af095cb5b94b72aae4f8436e959f204209d40ed555787664cd2810c2572d6e1b74acf93e12cee592c35c95e127c61ad41b69557051a2fec81083572d26586c81f559f8f961f0c1a2959eacf3310c1b653e184ae5adc36e964b27c2129c09853e1ad6e1ae49f0836717ae095cb3b955782624accb5a53e184ae5adcb3b87cb2d52555c9f056778dbe04c236ec6dd0261555e1de9034a7c35adc12b9679090652dc9f092b32d054f8635a87cf17f6551a621c7cb0f861f3cb648363066e1ea2610d69127c234e493f87ed0daa09744978c431842251c3249488a7c31fac9f09556911b2234b4896cb1a7259dc93f56cb84ca4a02b64d6b306d92f5e31882b097672f5c5d94937926e59ca43bc66910ee21fa940c7eb25021b52b63c1df02064512b5bd6b7077a095c17b869f2d6d49fe93f9672ad8b0c9c90856c399a64a7c65e56c1ad765656aca8cd4ad7f32046458c89090a5ae2b5bd3b72d6e59e432c82570f961f543e187cf288252dc95996bd04fa04bc18881071e815af624196bb997a259c66956b998ee259c64456b78b1a59e4b5ac4832d055ace19d8362ad635abc8515683a76e5ab2af0c7cb0f8657829e6cc4b18b22ed49e68c5cabc319ccaf083ab2d065712b57cf3b057e3f6a438c13f10e15ab6627896718b15aae6408c89090a322ab31d4b703b524de49b9662a55349fc95456a784d65a9ab54c7310ab95a9e12f8c28ad171144098527f926e49faa29c0b128a55a1e627952518b159e612b8130a52b4a541fd5675851e0bbab20d17506d93fd63018ff4ac7b050426d8cb8ac6b4b94797517586ae0d1a043c037010e45d48ad52178c0a429a87bc5fb21ed3d0631882b29e7f187c78dc2bb26413c6690b86050c0e41da78acf3f1e2a3c6426c8f1a9e7f3cfc27284db1e8d3cfe7a084dd1e7d3fce26d8ff2ac5315fcb1a5623a14213947c85585a0ee41c42718f86a78b01342798bf8a567497c79c92b31e39497e9e2925f1f794f1615f82b920214e2e45788bb085d4b4684d84dd09ca41ba959c2bf05763c8a7d0c6f50e4d) (ReplayFast.packedGroup 6 0x1afe35f841508fd231689b81670b1e30d225cc59f0b423ab475a8de5028e12e447196a4885310a42cf859d090635bc139868504f2163424185c30b3e2fa469b8c351aea579c6b946bb89a23af477c84e109a638248fe8eee8853120cb7886bb086210a235dc54d090636cc38387cf2b321aec35f93cb0be110a62a686130c165b540f18ead2d923aea0f1c8c508523b7471186cd03c5231645d88af118a2364afe944d1c5d5b562a6860f1d1d36ce3e796ef0a5e11c46d953cb8b3a15e4574454dadaa15e42d1859d1aa25b5474a859d0a9a5b9c25d8d5d0b0635ec38f8d788a9b16842ce854d2daa3a54b7496e31b121c7c6e74db38486092c6d985748a9b5b542a684832dde5bcc3e787cb08e24f2c29756f389065b54b79824b2de15bce241854d2dde5b5429787c908e65bc6218886488e709142398574addf14b4295824b0f9e11fab72d34107b55b56b6b85872dae163474a859f2da915362a6859f0b3a5b946b756ed88f211ec3e7824b0a655bae1228574adcb1534b72859d0b0635eab74c5a10b3a160c6cd56e59d2a5b9438f854d0b3a35e2b73c5a10b3a359a970c1fb25c15b962a6859f0b3a35bc2be854d0b3a3572b71c5a10b3a167c2be8d948a9b15e4b5b8e950a9a16342cf85792da95b862cf8d4eadbf167cb6ec5791ab55b6e35b8864adb3042c23f56d78b3e16746b756d59ab635d438f8d72abdf0054af756d38c521d142f856c98d9a5b2276cd6d11db1013e027911291b7090c29748bf91b622fab68c03f2d4a5b3e46183faad9b1fccb0e56cb83b2026ab64c5a30b3a10a424688d911895b1e00f818aad8711ccafd56bf8b3e16742c2858f1add57f62d1859d2bf95ade2cf85a11ac95ad622e8ddead5b111473a56a58b46167cb5256a9817200ba214c5a30b3e198c21456a5814e10aaafec6cd0919103e2ce85a31aa10b3602e840e83c7168c2ce95fc815b449c05682cd03c61ffab51c56f099a1324b50c74527115a3e1cd9192ad0f1fac2da4877851221dab42c0792d093d267a482b6ad0b18dc20e5683a386456ab3ec7490a614e4e1c09392ac431ae48989621062959ee2ee85d50cad59e625085c2a8071814a014baf980e020c5d7566b84c2020c8835507aa0e44c2b19c2b5226158a6387870b0fb1589e3a287d90e1e14cab10c10d05c157f6a2695fd0919584e85f862b2bf601e489855ff8c5a0ad2afec8db116557ce38287030fb1221637b81470a2a221425a55e18eca1e22aecc179030a431a93bc10324ed273e1cd89ceabab1ac414f86faa1f3099c87c55cf8e7615043af50f9a1f2048a8cac49b0d6e46263fb86ee9ba3065439d87e907ba229441a88ef128e37445d584dd0eb5147e0ca85410a3d023e3f5808e902319243f280f9232a20448c455cb8fca122c04789091216251c49887570f6e1b5a047c269091616da046c08f00020232ae2c04f2821566e2e985d72b36558c266801f0839570e20c96132b6718cc3ec4bd18ff62f42ad0d35f06321b0cb09559f892a4eaaac6d3eb005e431c0368318ab0b0a3418d55618032008404c554584ce4aa2a97c26707b5507e2d183c90d62507c1845515a1f20482a77c041052e53268a08168a657183c99586a0a78b177c3284fbb9f7643427cbcf972c4656129d6c5e32b9d293e5278a51005d4e862ef95faa63b352c6b08b911abe34cc641864929d94bb62e985dd0d414b9e1b382b4a5b30264034806f08fd4a5620f807310c946f60378098a2e7425c83984db1f2543c6a8a83dca18708f412280e3285658cc0c292a682e71f2c3df86ec81ff03fc745416d8282502a002c173000a05b2854c62b0ca940c630485dd0ca5392e14282b900b6392a7f9c141027e42a2601c3971805371e1d791d0984b301463f839918d9308e6128c229a3b0c349684ce19af634e41cd8c36997f09d40be9247044d30ae01d8dc697f708849e24bc98cf24c725e3c7772c412da61308b68966b1d145e349e380724b9a473c60125b11d863a28760909f18dca974711834a1c42065c0330195201e145884e8faf0504473472f8326201a2b9c7cb0f86189c2b9872f0f5114de68e8ff31af214dc6b5472f8e5e195a359d67d2ab5186e3188bfa8ae71b6cb5145298a66156a24ed4ef19c22f2212bc7e70b6502d612b80b5093a14a41de90c320621baa294c0b50d6a1acc29485728b23005c00f809a8ae702d412b87cb0f8612743d487d70ae607649f187cf0d6e1ad4a6a81c3012609d419b83932b3e555c2c886df0cae04cc76485d70bb2176c953815b0b26160c26345918b221baa2b9c0b50d72127412b92d12aae1adc03e87cf0ae659e47e193e3031a4f4c30d47d78f961f0c24e87a9072656cc05a959f0d6a095caab87d70faa03140238125025204ac37586570bb2176c30689e303b2070c04895fd04aa00bc0ee81570b2649c46998d610fd24d0c61849e3816a1ad424e825702561bac32b85db0bb21ae4968955706da5554b3c46bd8d7a2cd44f146bd8d7a27742a08b2c8d7b152429e89d68c370eac1c986bd0c3633148de8cb5195232fc3f383c52d8d1af66749203198d186e9019545179514fe91d93d4893b1a5405ac0b52d0a186c35d86bf093a14a6397872b2ba1127629f861b04ae1f0c0ec849d06d602d43e587a92b660e4c1d585290b23120cb61452984ea042c3e78133088e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f62b79c54903264f52b78d56516cd5bbeb2b83e0a63708ec125931b07c15b8634e868d0be1554e8f185f10cde44a21b0c3612aa5364e2a196e0987f30fc6a08d8d2aca364ab74c34105d95b9e3df8714adc715ac2cc52a58cd619bc95256e19772152464a4ff1976a31646278bff18ba317c2a495649fcb05e41dd83469eeb3f947f884db1ee95b7e27092eaadaf1c1c26656d584fa04cab64c43310c9303e6058c0f0a922ea2b5bc4bf0a1d5aa61db9308acc33e9427190d0ab3319bcacc5657847a0c62afec2790d0957d637b8324abe30bdc05b82eeab571f043e786ee8faf135c3eb5599aa5a0b7405d8318ab0b424c84684df20d955ce0848318a9d3042c35b849f10c94b7e211874325be1474204856109021a8c48b54698d2a1bb2496c25f0b69234633782e91b5d11ae39d8541032a122435280fb08d6234428e46d1925a1b420cfc19f2a8548d691a8004a8cb31445c08083178951363a6957290eb21d48f044b380ba0fac40087ff09665032a24c2f91cfd50fe15a887900e244a2a0cce55057e505ea348858a79715ac26653a98a721d7a422c193108a0d4a9b8c1df073208229b4c6b7082e11fa9a3c25f2d0e4d1c2b35177857e45da9a8c4570f510a8e09b82870dee04fc48987ff05461452994c5a926514b1e22982f6a563177c2eb8656a5530edc992524981de58b28c7c109226f09bc0729416a2571c3419a51018fee1a6425086eca1bb04246d290d98fee129c22e86eca177122495450af8212595a7fac6f502825062721c3a71c853e6e1e3819310913e6611f824d03b53cc6121838c9e031f8c0f093429df31d1c19583629def16d49a385689ddf0e5495581df27513b7635b84970ddd3b563f395f09d77121c89e47798ef256aa71cd6851ca11b4e24586d3239138c616d80bb2be937963538dd18fd6023c24594e89b1318046c44db38c920b0a0dcc1b904c64d426cdc5fb052936661318dd0819b4d740664d978bf23fd26c4c03d289123b647690ba8ca7178c2ed86529a870a3cac24d2b87a21fdc35c87d89a334ccc1134d038076080c0684c998c0236dc4734c4184c6099c5b24bf584a6169412085ab0266354a5f4c289014a1ffa4a2c4630a26353249ecf31289923ee302893d1f4123b686e84d921b1231637a84b68fe71fcc7cd84d91f311fce27284db215d1e2671c82968d83213c08a96848d77097c99f4651811e463cb39454d91f623b225cc3d10d821f62102c25f2341078e2d1820503c65b82102c57904091066315841888ef011cb54442984da076a207d3710f15081620781e38a9a120c25c860f0c161bac23b84310d7612e43288483085216746bb854d0c1e184c23b87170f6a08c411587af0f362fd40f18d7b0b0a117c77c87891d7a30dc062895b09c2210410244b9885211dc25c854d0f3615f439a47b98fe21cd235dc65108ee10a43e187bf0a9a1ee42d0859d090614d421885850f3613f423c84730a42362462085571b32366c1b583d91a8519462bc84778b3e16746b784290fee167c6b884290ff619442a687170f72167c3d784770a6a1d6c4a688ab1a6e08ac3d783dc88ef10a43fd8651097215342cf8d370fe6184c30784770d761ccc6ad44778a9a1c5c3dc822b0f5e1b3423b47f388521fcc25c854d0b0e1cd2328c59f1ae512e62cf84b91ae610a4462854d0ca212e43fd85350b3e34dc3dc87af0e2e1d6c4a688ab04560f72328c4b92d6e10a446287f30fee12e42a687070bae177c3e091d90ca2161c2a687170f721ed42cf87af1ab635cc6b88d7517d2151c3ad8ef7128a1b34aba48c5adae12e62a6870708521f0c3df8483086211ce23c847310c910a646284b9085216745fac57d1ab92316b6b84b98b0e10a4b6f4471a40249e2214c471085216842ce8ebb1b36167c6ca88c509a2153438b87b90f6a08ac3d78bf50cf251943c486f30e0a1c1c4ac8953128e224464c8c410862115c22e857525c209146959101073249749638d071b2e12e427084db0eae3b5432196d09933167c2ce85a11b652fd621485a10b3a3aec6cd859f1b2a13442a687170f6a08c4115848317ea184c30592491b2e10c42c2845f1882031464c8393073234ac0fd92e1099638c264cd37123b52fd646284d10a9a3aec21485a10b3a366c2cf8d950e2e1ed4118822b0f5e120c39a87050e0e10c495885850aea4b846818c41048a34ac88083991b2e37948ed8bf512b2254c1b3888b234e34648958c989d77167c2ce85a10852160c6ca4eb583f638c63bd838c9c5f25746e7c8ab07b536ce2c28d94918b10a46e784718af211c2261c62b287d11c6b5b842988e2167c2ce8d6f085208f424186850a6a154423888c488ef0f7423ac8870eb111c621482510b36153423895f3086215e42c184d10a9a120c39a860f0c161b9c2a6860b0c1e184c2ce8d791aee078c75e8f011c6219246ea41e38a9a182c30986cd03c63aea238c7cf0852092c23b85330986153438383f3090611d4089810f09a21674a3285790b063ad439a802f0c26117c0768cd2885336cc24196f1085236cc7178edd0a421534268855d0f9611c497094ab0b0616741b583431846399a76ec4832cc13ad62ed85ed0e6938be2bc8db29bcb4da49564db388525b5c2a88535118b167c4628be891c7182c39a48c58b3e35cc2a687170f7208ac11a87af1189) (ReplayFast.packedGroup 6 0x2bd25e6c535156627425dfd0b709a642d25aed72314f12d56a22952e96672ccc99a89a8969f163c4de4b0f8d4e2c3a59bc2b91e552ca612e81e1040d2c7e3b287e30f152ae6053803d0c0e19a41fe946b115d2ace1f783f30c41092612487d8953b450c52ac36b1595293e2319339147f230ca544a3d83de0e2237fc0ab0dfd28e6142803d014e4c4a518c2850c02198c5df915a945f1f84af14197832e122c9824a239446511c7eb4a2387da41c250fc0370c0236dc14b47898c4a1e22362cf370bb228b47eb86c5057e403c906909c943717fc4a842a98c4a0aa2508c63b0dd127aea4b8b3693c309a43f789e10b6e242c88789eb0c8a2b7c1f683f1179a2bec062869708bd27ae01680230052006c52749e5954e525c59d49e18906121c3228ade93bf0f1c1e48a70937f14d47be4741892e19161f783f12e41158e0d086448a1b1264b1543a581ce0bb2179c6b921b909fe13f86cb159509fe56582f3074a09fcab889f884ff0d2413f899d2e461d04130850d13fa285c50887df13d6020c5118a128a1b26741d8819304c206b41e383492e46008c2f083ef07e20fcc8e8922516961f043df87c3056a52ac98d83190a6603cc51c859d2e5a16d4482890b119a203c887850d147a55b45aa450d937e28bc5188a35147e4ae42b1850c937f09849a24741933a5c8c3a083b106d6274c4f089e50d4a47444ef89cb137d09fe1b58a1b077209fc4de4a1b87661fd401185e107c208f4b19427f933a5c8c1d987f504fe0f821d2c2f31596267450d8a1f06ca0e9250fc365143d09fe130827104fe27f44f58a0d142203ec041972d24c5287e130972313e22a3c553827107622a8c3ee8a1f0106288c9928aa0944703ec24486a50c92494250dcacb0e360dac4e349cb8c9253aa3a0c36b13791c6e1b28aca8aeb0d7c15a43a5877227c2179cacb133a0e94528871b0aea0bcc1b28aa685e70ebc0d697230e820e6417991fb245628ba179c7411b8e0ebc179836515390bce1cc876704b6121c95e913d236619e448382c5107a0bcc4bcc0c526e11d066e3930304b65c8c5578abd01f6121c5119261227915d638d8a512606267412d9723004617841f883f306920f1c0c983af1b8e272c3a08aaf157a168c07d8487227a241440781dd03c22ae42ba87bf0f960f8415a96568e83064c1e3825b2e460f8c0ef8399143625e458587e114aa45142d991a10e82046c363905d296a418252ac5491621286e0ef8193078e096c2d180fb101e08dc41d889726e24bfc06282c505d9272e12d8b15158e2d4c2d180fb03be121c7cd891129fa2d7238dc99d2e461c6c07d896f86d6274a38dca51133a1c6c1b58365138d1c6eb91879726061c6c0ef836b13951e5e1f783f30b3a16842d18b0b13a62c0c2a886208e375c8c38d891106d6274c4f38dc71d76277a38dc3c706924c0c12d85eb004617642f385e107de0fcc44c8849031a066415a871b06d6272c4eb92ff0a660b143e783148e370dac4f3464587de0fcc2a8852c8c7f276c97089ca8b630fc41f98aab25c22b9a1d2cacb0b6226742c681ff0f2e5c8c2f085e70bb217ac53287f504b60e94911972d0bd617642f385e114aa29a44e18a1b01f649848e443a58efe0e9455985832e5a29a42ce825b07c61fac8e4896f14aa29845258a1b120a03ec3528ce703c21dbc1e289172502191431f871b268e1be4b1c4ab38bd617642f385e114c91e5e3fa80290bce0fc41f98ab307c20e943cb82e124ba5bac93d4ab38d720f4411e82412e5244c43ec835f23fd16c6565923315961fd41db83e104765aa4981858d133a096cb9185eb0bb2179c2f083ef07e65cc406285830b264b342ce972d169e03ec2d889db13c22f944e58ba30ede1fac35291c9078a560a2d8c5b1163e2c9c559971f165207843f583c5228916c60b385450b614b3612d8b0b157a277c59085a301f60f140ef972f259a4d22b98cacb076e1a7c17b572f87de0fcc0c981952cd72a74a4b8b2eab07275c48285330e6e245a5a7c3ef07e62abc5858b0713a62bfc5d181670a8a2c0cac19497151d264e4c9949713512d2e5a58b4f0fd62d525a5c7e50fce2d2a51cca39169e2d2c4ef8b2f0c9259aa919c5d90bc21fe434c9232ae5b121c2458b0eae5727c4a4b8a04ae5300a42f387cb0eee0b84894525d805a008c01485e70bc2588417081fd056a49ec11e825304960d7c18848cf8e8244f243bc2cf05e51c6e95c88cf129118860d0852c881f0e640ef8767078a1f7c352848901f6168c9b8925d081e20ec33e8891119a245c38d92ff257211b43108876ae4f0b3c176572587324fa2b91c6c307de0fc408a8480ae431adc23c52e3979a4b8c9914b298a922ca2b8fc3ef07e6064c0ca971ca23b045488e571d9526525c58d571b8a8e571a447c2652c8a223c1a9571990164dfa73dc13f1cf55c5e13693b0ae2b55445ec57138d8244a2b88c3972c9d5c3e6148d3f2366346a9d3d3a7228553469af937f29a138f69bf8e3d06311e7627092e48f271e743c987d8ae1b12642228864aaa7183caa9570b89325a12b84c57909995c1e37686ef2e0b18ac90a5703844e07bca375701aaca301ab7fc32706c55bf624f86eaadf7129497b56f98aa2170a8c4c4a723115bde2a791d8adeb042c24f8132a57b097c95e569f8cea0e04171466d8d6e5a7a335c66b0cda)) (q (ReplayFast.packedGroup 6 0xfbc1f9876d15964aa413b894f0476155c3e785328edb2f344f089ac8c7b1a5c31e464395ea2cf43f380ab179a0fbc1f996970aaa1f3ca4b86e92b9a2a6231ec3ed07e2039cb1743b9811e0ee457544af81562b8a1dcc0ab15c6165c4fc8bcd07723e8c13f43b9979a2bd48c88741244a0ee47d18aca8773097c57a87e703d21dbc2cf83c5095e555c1dc44af979a2bd44b9891104be07a42cf84af14ee494407d8f9b138912be57a87e7078a02ac5e683ef07e603e4af1818d095e25ac358925b0e6e14cc1b58556895f2f344b9891104be1f9c0f4859f078a1cf47cd925b0d6225ba1dcc9a1131e218c1b581030d62544c4c2408f95e62d2c3bf83c515ea2f341f184af13022cf44e8859d07722c1cb9181e514fa26b435382690916023c6f289052cd218f432189170ed61db48b143b98b3a27441e28bcd07de0fcc352848513d6245c3b5876d0772282412f81df240e24444fa827f159629f41b5810313b649647cd91fe93eb2f347d143b9890a1a944c0877f07722f34aef890b126209ac1f196690dae18f44fa49eb890a2f3448292072bbe0ee450444af895e2baa36ac4ad2add12be5a58bcd095e26740f286d50d4a1a9c53b952504fd1b5605586d515c525f639d873d2e391b565a584af133a1b54242876f0b3e0f1457a8bcd07de0fcc8c885af120a245c39e8a8b292e2b9236ac1e5078a2bd40558bcd15fe46444b5873d24b6165c4fe44af83d21dbc2cf83c515ea02ac5e682690916023c48284af0e762e8c36a44af979a023c482859f15ea02ac1f783f3095e2c6ca4b8a930e7a1b5648b86a50d4e2d7457f44af979a023c48288f9091609a42cf877f1dee159c25789eb12fa1b5439e89170d4a1a9c581972314f51b565e6808f121624c4482848b07c6281448b86d529d61ce433189f58c86458a4f5cbcd011e2444482826907de0fcc4f58a05122e1cdc299818d109203e407d89f4940b1a9435389f592d65c8c92849eb979a023c48282690e7a245c3538a750ca209fa4e2c36b1389275e35286b1150127461f783f30e761cf48ff49bd88c626f24e7c7372d2d272e7d884d91f3d26f61f683ef1f5613647ce49b387de0fc41f98fad1f5e118c7d449938ac6062a3e8c7d12bbd263613294b8909b17e4914861d109909de13b92a892e71f9c9034257a476095a41cc0970d8902ae2c980aa8e370fc41f9891727de1d9486e463f8bd617642f385e107de0fcc39d873d13ae525c4e340ab8b0e02aa30cc1092bed02ae57d85950155160639e8a94815727e40558aeb179a559452a450d8d4a272a180c3ef07e61cec39e966a854f16842cf8b2a815702ac2c38aea83cb0fbc1f8850c83770fc41f9863e82cb1fdc25386ec8157274457d81e501564974565857d16862f343f0825f0b6624244a3888b106a0d9454c93cf2de6522415e8a3482bf0e6490d40ab979a1f8412f85b3122222ac0559143159502ae0f087e107a609fc0558393075e16043f08bcd04be16cc483893b0eca1e3433c81e1234203141e9827f121a16741f683f10c322634180962f14d102ae1e9827f054e05940af8765179a1f8412f85b3120a23e40f0856724622424477859d09a20f8c30c81bb06ca277c38d80f3046602ac07c80fb01ee25cc5388a770022223c96f88e9280d1c6e12f8bcd0fc216cc488859d1f362a2a0ddc3d304fe2f343f0825f0b66242441a890d1222167441c871b131e06ec7cd836514e11c6e5e687e104be16cc4848835122216741f783f307921c6c8a28f9b031a065443191c70f8214cc1b28a9492d70fbc1f98a8f292e2c0a431c3ef07e6264a41cc3d304fe2634180933514d11c6e5e686f9933a06ee11980f301ce45fc03e81ba8c330f4c13f85eb0bb2179c2f08a8314da0f2430c810301f22c4441c89b28c332f3412f85b3122216741f783f3228a3e6c0ca89eb15450a9e5e687e104be16cc4848835054e1f845e6825f0b66241c41e89cf0e3516065e6825f0b6624442ce8a43079203e48a28f9b032a2972180ca4307921a9c48d873b0e7a29720f2c1e50b2a26f20f2c1e50b2a284a0f2c26515f61f845e695bf15f60fbc1f981e5292e16542d68bcd140a06549ea807d0ab61b120f2c2650fc22f342d98909128e0794b79861883cb09943f0859d179a0f8c44581e50b0218640c9873d06a652249e781b70eb60a2c09f85f7057a187c02d8035229620ac42e8137122616cc6fd8301120a1aac9f746198b2a27c22c0c6f90e321d6a0f2c88b179a09940f282a7836e064c54541e5979a09943f0859d09a200d42d9890512220a9c09e8171105604dc0f28ae703d22a2c180c73d06a657d43ad41e587c60fc41f992e10b0227d44b589f103ca53fc9e742a791f200d42688bcd07e20fcc9358ae725c216044fa923313e24fbc3af83531f364f3c1808619027e015c15e82a702e220c443149e587de0fcc0ca819313c949765e69564a4a30fbc1f98a71292e29ea919c3ef07e61cec39e972aa4571ac4a405225979a288a8ffcb2b292e2a628fdd575120d42ee5e686bb267e09944de43b987722b2a7bec6a521752f365e68f7d2c1543e63f190f894ff0f0c1e4827f14fd437659e92e1157942de3f686d6a16b09d48e64f7d9efa161c571853915e93df65728bcd8a6a2acc5e689d115d6152457a4bcd8b0e2f345714ebb81f626925e6cbcd0a8e) (q (ReplayFast.packedGroup 6 0x190c1f983f125c22f3457a81bb15f616bc483893b0c8a1f9c54c87652bc21e2c33c83930d5a09fc1cd89f1148e03bc43b46ad81562bd43f38afb179a06ec2d78765244a24342d685610b460fbc1f989df14e21ac44e7891a8c8b2bd438e84ae8ac315845758afb179a2bd40dd85af1212251c2b09225095e2bd40558bcd07de0fccb4b87372b511476256851d045a49aa321c73d2b51158632184af15ea119c2c787f288cf12bc0dd85eb0bb202ac39a808f15ea0fcc57d86f90e3e439a198c4af0376023c57a80ab005a006c1f883f306621c7c5638b3b13ce4b842c78b470316355450b4331895e06ec2f585d901561cd401683ed00360fcc86290e709b6272c2c7818a837702ac57184830bd617640558735011e2bd4233833103761e5c2b086450d5a118c44c46ad89b6023c055802d00360fbc38c8faa8c8b06ec055808f0d5a16622b0c7970376119c24185eb0bb202ac39a808f07de0fc41f990db08c615842cc92e1157a2abc322962b12b1158657a8afb0fba0fbc3cb85eb0bb202ac39a83f321b6119c2318ef30376120c04783f10fe616c456f89f915ca11e439d86a32b5d079605583ef07e20fcc2aa96ed15bd06ee1988483011e2bd42c781bb0e3e13642728ac716a607bc1d481e513ce09b40be89b3044e2c54072874083cb2f3413289e5247a1cfa0ddc5eb0bb202ac39a81bb02ba0fcc1f6909a83770cc41f785eb0bb202ac39a83f303ca436c7798bcd21de07fc2c2858f08ce120c1f683f11f6e08847b5845f014e00fc33c81bb035a073c7a3811d00ba20520f2c5850b1e0cc423385eb0bb202ac39a8af509b6158448a84ad03c915862c7848307da0fbc1f884631d9a3eac110822308be19e42b08b3d090a2d0434c8a608ac311942b084ad15f6078c5e683ef07e61f74af0895b12a6243448b873d0602121c2428fb310c62b2c99a8b33292e2a82198c7bd0b0a2bd438e83308e831d044db848b16b10cc62f585d901561cd41f683f321961ef41f8848307de42f448a84ad0b1e07960f2874115bd07960558adf09060fbc1f883f303ca5bb44d48331165d245624180ab07de0fc41f98b070b1e07943a096ed167a26b4198c48b06611ef62f585d901561cd457a83ed07e61ef438e90ca8f7b120c2f585d901561cd404783ed07de0fc41f987bd217a24542cc92e1155e2af40f2874112b3265c2458ac0922b0fb42f585d901561cd43de83f109060fbc85e808f15ea226637c87f387de0fc41f985112dda158c4b58b1513fa57744e947bd88ce120c2f585d901561cd40478af5005a006c1f783f107e61c7c26e8ac725c22d1c2cc84ad16765bb42b18b15031626f2233c5eb0bb202ac39a83f10f2e42220ddc1e309062bd405583ef07e20fcc2ab94972dda1ef43ee81bb06022cf42338b0a83772bd43ee81bb138e2a6413295e124ca1cfa0ddcaf50fba078c047873d0fe6274c0dd846788ce49a4af047f38e7a56f23decbcd16a6279c55387e704ca571a3cbcaf50e3b1c7c57d47198316158c37ccae5095a16c2356c55f0b6116be3f385ae8c7f2f341f890e10b72438a153c73d0eb509c604783ab077a292a11ac0b50dd9023e047858f046a27e2047c271046a2bd41538a0d0156280438c827f00520dbc2f382e315961c7c2f585d9011e1cd401683ed00360fcc31f9047208a136c7c1836b031518fe11a8af5054e28340558a010e322b2c38f87670bd61764047873506de2f3401683ed00360fbc1f98a2306d6062c2ab90bb292e0dc419a87f3215509c60558ae30b0a0f8c3568af5054e1f741e28bcd07de0fcc575859d0e3209fc56582710e6e1cf44e8853314e207a40c681a10c7e09942d98a471212241441a880f01f21be2138c2710b3a1f743b383c5179a1c7448c42718e3209fc3ee8bcd07de0fc41f982710f2e5bb424185af0e3a24223cbc9d7161e29da138c719159609c43b3879707264c923cbc71f0fba2f343b6c78b12b21c764a395a88e331d9c13597108a9b1b542a689608d5b0fbc1f9949707c702ac5e683b98aaa288a153c08f15f508d60478afb0eda02ac4b789d5046a097452a423592de08d43cb876d01562bfc1dc8af50fba0a9c53c827f0e3a1a9435486ad0f7a02ac3b6897b07322bd43ee876707c625743c591972e4a1c6448a89230cfd1ef61cc8dce8e3b1f743b383c50f7a22ac8a142a787321d9c0ef83c5179a0fb41f886b10f7a246c4af8843121a24ec10485b32e4a03145118b210cf216e422f423592de1db41dc839915ea1f743b381df078a02ac1f1972303ca1d0453c89a5164e096c07c86a7054e08d43de95b1108621f444c871d0412057c8e783091a0e029401d813b05920a8c9ec496f8eda0ee41cc8af50fba1d9c0ef83c501560964b8f896f12fa29e44c08aff054e079407c89a4854f2f341f783f107e6451459084950af25bb423c82a70d4649524c0c5a3245525f6055971f04b22f34b91827f15fe480c8a185a3164222a411b90af1d7525be3b680ab14b11db60ff85eb0bb202ac0478735005a0fb400d83f30eda062c84d476d95ea1f741cc87670e3e1e2c4ae88ab1539023e2c1808e8c87125456f463d84c659ca047c58d011d0ee657a80ab07de0fcc4be408f95ea2f3404787f107722cf43f38a2314c21a5c31e89ad04d21db424185b71212251c321476d8c7a1a5c59e877f0156) (ReplayFast.packedGroup 6 0xd9c35e434d94e61534207834d0e3212a21a6ca73069a1894ac786ad0e36121c38c89b08c4b195453986252b1e2622312c6250caa29cc146828f27d60c4c3e1823d144a0f841d78a188c4b0d3408c8a730a9a1c74362862505220a3c826837120791c7638c8aee8c4b29cc1a6862505220a3414793eb23820c4c3e595eb157d1c6e2a6828d051e47045864625a53e153414783930c4a2ab4524964705de031433c9252869b103c32a8a3686970ddc1a5834d24a91c66146828f23811956539828d051e470432a46f98a86484a36ac73706c51956539854d2b1e1b5432a86ad1362121c58646558bb6178c146865520411b56539958f081e0a345a486ad0ca64082356c40f14e6153436a86ad135d1b562078a730a9a122c2448b088d8b464c94f86ad890a267a322c3971491190e4f68395149118fea2685588c4b0a441478389071609143e58d428bd7099c7be45e7872e54ba2a6c1150d86350a207c58f081d14662f685db0bd2178cae8440f94e6563c9f5828d26fe0a3c8e0831301e608f43e793970b0e0a4412287cb0722092c3e186a30bda00ac01080270032179c29a858d0af213342f586250c86146406280f108ba0bbc1c9854d16322ce455a897f1406103c598454d94e64fac146828f23820c4c3e793970b0e0a4412287cb07221a8c2a68ab70c7e27ca2a6c5a314e64fac146828f23820c4c07987cf272e161c1e2854d142a2d5c552825b03be12240cc884a8a9b0f142d18a7327d61f3c9cb828f051a0c4c07986a323821d9c2a68b1d164a27fc54881e90fbe096c9ba454d94e64fac3e79397051a0a3c8e0854d1306281c59f840f84b6103a2a6c9610a9a07a448089ef10864f92321c991132a26ac4d1854d134d18965468afd16022ab42a68b048a33189428c89ef13e6281c2a689fe8a33146455b863f950a2ac455f8ac5078e1d0c3ef95ae8a33176c2f4828f0c7e19e435082ed0726146454f8b3f0a9a2c9228cc25b1efa14646e38ad88a33077c1e2825b0b461d9c3ef972512b6254c4698237122e1464236463fac1a297c5228a570a9b1d0c2a6462596722ad4501839904b61894b068a5a8c4b2cc42ed85e90cf21a847be8dc7159d17ae3e795c88bcf1a1422985ed0bb617a42f184512c1a57422f0d2b3145117660da930e84530a3c17782ed0cf2031411445b18cf258322c0c3bd0b0116be062960c8b030a3c34f82ee874b0a3c1d2430183f60c022b1c291051e0eac90840d5803609d42b18091233e03547a24563803604c4917810701a9158639e8193106a222c4a381b706a61d6c28fc15d17a9143631691f48a1714849af44af871a0e2433a8e0688d3042ca0e4467ab9e23ac28f43f39fae135c7ea43f18c0e17e47ec43ef85764c3a1f6c941008253221f1d08b21263e344aa8fd28773012c04c43ad8fc64bcc1eb433184be097412d8b8c86030a44147877b07210ade12e825b133109fe6488c0918f2559464b427783561d34aa38e5084e31fb494b41e58fd626320ddd2d3048a2592055c7ef0fa1025e34c82ee811f1d0c36a402d89465812014c5790ef9008e1e181e1290d006e011801b13f22f3457a809715d625cc48888ab005a29446e4918b1595008e2cb802c8037025c0558bcd0772006c04b802d0052179c1f783f107e6068429987c10f9e1f2404781bb08a212a4b918481004609145e382df075a532a0ddc01b1566023c04b8af503ca2bac4ce8af30a1a28b2047c3ef07e6006c0d085330f921f3c3e08737005a1a54376802d0d2a006c241808f14aa00b40dd82710f5106ee38b8a1115ea1fa404b8bcd0bd617642f385e10eae252c48685af14c9023e00d8097005a2bd45e68277011e40d438b81bb129624342d78aea83772bd456587e9179a28443ab408f84e200b2011c08f1555006e04b80ab179a008c00d855d1071025e2c6802d95f616c457a85610b461f743b28bcd0bd617640558735037612bc38f827f0a16025caf0895308ce18fc23489170e7a1cec87a802d07da006c1f984510b1e431487390eb09b61ab47d88993152909fe04b84af15ea1c7c3ee83e30ac2168c0dd85eb0bb202ac39a808f07de0fc41f98abd14fe0c049708b3d2bc219144a9871b08d2438422890e4812f09fc3218563179a17ac2ec80ab0e6a06ec2578af50e3e0adc285863f0ac2119c23487dd0b460fbc1f9878b12a6245c39e8097292e2a2a04bcbcd0046006c37c83310d8a128c04b4563979a17ac2ec80ab0e6a06ec2578af50e3e0adc285863f0ac2119c23487dd0b46158c2d887650f160d9c4a989170e761602285cefd0b723ba2233cbcd07da0fbc1f988ed0b72435a15bc4af15ea1c7c3ee83e3011e2f341f883f3157a0c049708b3d0eca1db213fc3e315d612bc57a871f244a1ab401185e108ce09fc15b85eb0bb202ac39a81bb0c7e198c257808f07da0fbc1f985b9218a435c87391b72066136c14386251f620ce428590ac88cf1ab41cd84670ac616e457a84af0e3e1f740dd85eb0bb202ac39a8bcd07da0fcc86290e7169e136c13195c70b1e27c2356c3ef07e6525c35684678b72119a37cc0ab0ab11ab61f783f3292e02ac2aa4645a1ae114486f46438eca16c604785b087c70fbc1f98643292e16b41f14643979a2bd40dd84af15f616bc4848947011e19143218a868c8b2f3457a81bb095e2bec2d78909128e)))) (q (q (ReplayFast.packedGroup 6 0x6c8be477180361dc24adc01b2215256600d91089267006c886402f803600ba2f8c01b0be11c3e387856d099d24662e284d1051a4acc2ed8919080e3f3248cc3731fba171400184e506823db22e2c5c5122b000c48c834112292466146800306823de22e2c28d2566008400c85c52d965a422e2c373051a4acc1a682910042006448c829f1266010415d9053214a17148aa493385223f647e48dc51fb92466148828d1f7a4044800901500821d5446949159eda0aec7c948ed8082234e37b9402913304fc37b948a9107000c1d789988bdb0ecc53745e98bda176c2f485e3148a0d9c4e1487787ca4ce401f929090e717fc89d4807827e1bdc40348638f961bba124c2470491194e12f86528c8b175c322484387362c7a41cc6a7216d208e2ff8a4e902b042cb864651807e0fe22b0c39b1e0109ae1358650897b12f42b047f39bde38523e8c11326d11ef601e89328f5b181c6cb47978ff245c23b6c26b18811d0e13396728e831694695472f87565b1238ec1e31cf91c6e0f18eb08e13078c713470183c63b92368c1e31da1195600d82f9069a431a02fc59f00bd194e3f093548c8b177c384464385161cba312c03d284115a612c92ac8ac3177cae0442184b259121bbd27908410dce1a1800285ff0ec452642fd8216219217dc2671046443c8d388a70df61eb41ee40978106047a001c0970b2e000a04bc0970b1a000a114d2a323520c2204bc09700061a7cb3a8097812e0a44147800324220d341468a4913da298c0ef825f05fe08a4801837705fa0bec1b98a450ad229343fa91cb0c4a28621b9c34d053e286217fc59d13da097c148828f0006484452481df069a0f24321837106e629341b589c114d61f9c2a48365148a1cf42b0884505fe24622b4c59d069a0f24148828d0fde4a8c45488a1046e15a448b40978006009c00c86450fea472c911809701e227b4001802b051e006481c8f5704063e042c9818a8c8b0a4414780032422025c52686432071188e3b187650ece57a22f3c8a1234e22a41e480f904ce1bec1a88236874b1f8ca979143130d0de61bc862306f50d3e01b8e4a84530a448244097851e0bbc22e96468007025c1a68021051e00640018229144a29345549647069e3a9c07183a5053e2a2432283711f8e0ae42f38f288c8b0a4401080191f922cdc2f3c36701290e96148828d051e3fe41b89000869f591c04b8a2501ce0d3a114c5e7074a0d341148003012e17b414885db0bd20a342f1828f14de292432287e32006399c81c829f05fa29141eb944d1142296c9f7873b14d9179e1148003012e179c5378a49131619143f182672a5e399c32945e7812e591c1a780ef1d4d0d3e010828d0032400c7e582b901323cb2114c003069a0f24148828d051e290450c8a2104521f8c1d289892006399c81c904901f2099c2f382fd06ea22a4450823727de06341a7873706c62872003c34d15aa2b4435380068c8b19145264653915222841a683c905220a3414790032072412414f82fd05f60dd452293ef046e15a639b95e4845329041cb8a20815344442da40078fbe1952001c09705220a3c180838b07121d8c0ee81ef00062b645a28a1504ba001c2b4890111560f743f48b5a800f000c52086d1154a0dbc1a6829f05220a3414780072005000e148828f071207bc368836f012e0d3414682290ca61c6c14f80a90006001e7de8ff92002475433480b1292a21cc8938f79110621441a280072029000e1a6829f051a1c04223830106de17b4148802b051a0a3c8158fc11ffa405c3c386010cca40b400193df20511c06224900881530a44147838903de02a417689ec800f001c49940a9869a025c148828f071207bc11486530da21c6c14f839b149a02a4176845d06de0a341478fc51ffe111c81591d5224e214422c9483204502a604b839b149a0a3c05440038e02000c9c2471b95120e6c4f74653944a0e6c4f44229812e0d3438d8653053e08a450c471b85220a3c1c481ef07161d8c36883011512291454b89ef04ba1c6a114c291051e0e240f78301144a28cc4f487e304ba08a238dcf010e364be2329c28d1f7e0a3c7fd836f0ca6407c2228457203640648ea91c329051c6612e92f88ca70a3404b836f06020a44147838b0ec60e240f78ffb1f7e02a45268a5f13da097478083ad25ea00f4302968323c1025e148828f012e4cd41d287190e3a29bc3ef874107161d8c32947418e32025c1d28a6f0fbe1c7499a8a490ece194e1a68a19053e1a9c1e4828d06d6194c53589c10c921cf49e78e4d27051c7604b83a50e3a1b44522471d812e0e94522834d0e321a9c04b83a507920a44146944d06d2286453789c11492296c3ef87670b4229ac39d8919128e1924ae74719812e4cd41d28a668da30a44146828f07160e243e4955e8cab1b449c840978a321c6432a8097051a194c95946558a32025c8e88655069a0a3c4c48a3b04d21a9c2458db125021c6e33c80c505e91c6601080190d7b0dac04a46ad832a1f84adf93d48c470b243114655935e28dc1b589dd0106298c04b8b51169a28dc4d7802100322d243ef836b012a27741308653051a0d341488649220e3c9c596829f289a2a6a312c021051a00649118fcb200602542d8c2b91e59025e14780968a9b03142d8434d94e60a3414794550699103e2f682910bb617a414685e3289a) (ReplayFast.packedGroup 6 0x514c5449231053e2b442189008800f0adcb06867900060ebc2138623145203c41c9869915aa499c5698579000e192456b42b781e2000c1d783bb09660e4c15b960d0cf20b243b392f885930adcb0680f1004e0d2c34c8b56856f077c0788003004e02b41c980c505d60adc1a58b57226a1f6c9a142b7818a077c00183930fc64d0a078c02700060e4c4da898b11060e9c1dd87e3074a26544c388a911460974420893b2e4a19e44bc960c804f16040138003077e27b2013c003077a0ecc2b182b7004e077c524402780060ef44c5877f00060ef42b18519104e009c0ff801901e228a41a68021051a03e4524854d05923ef414f85e9035a020c04a8f1c8593000c1de877f084a22848d3834d01f20a342b383030df60b2435392b514ce1a548094567869a03e441383c905220a3414f82b90bd22914091944d03c64e3c52d454d9e9e4b147aa451991521096001839307aa1092259c26704b627da1a5c1df04ce0d3407c800307260f24148828d0d4e1fb495588a91142469c44886fb239e12cc5a2859f230a1dbc11b834b122e063436a8aa48967000c1c9857923262d42213c003075e0ef456c4425800617b452642ff80060eec17f800286f31fc4a3443518a82560215ec9c101062862056c0ad057a2bba056c519015a120c34c85db0dd50af6056899b09122b72056c00307260d341e485af0d4e0d442ce87eb06f2153407c8269084a02b4aa292d5254608a445488a1114e209c8d38931115a473c41c803300b619942fa861f057a1a0c48f89251242449c42e8817103e200c8f0916f0116505432781df06962112212c26901f21fac2ce86a711aa233443e88291256473c184812302424fcc36b805b006619942fa82bd0d06247c492912710ba205c40f91e122de022ca0a81df1f3502b62d783790a9a19ec1a88269069a1a9c94e846d0bce4a041a686c5084a109c1f480f9050647244e88db119ce2414019805d0bea187447c868322c6247c3b480ad0966159a362c42704d203e43f586a7239e4b8c43d91a7121a209c495892d02464fcc36b80330bea4cb22f3c54d0b5e0de433d929d06a20d343f586a70bce21ec49a91cf27e61b5c2fa943b223250f233dc00316262b341db8a528bcf09a43f585e68a9b0de400189b50a9a0ecc4cc43798b5e0d44001839306f21b14441898a86f316bc1a8834d0d4e09a42a6928106f219e41a68db1018a09a43f5913d260a583450c4379869a1a9c3f5898913224abc1a680f90d4e09a44c8887b0612473c33d867d0fd6167440d88d51052048c09082bd00b625b41bc481b869a03e4353899110f60c248e7867b0cfa1fac2ce929d08da0fa4033881b06f236c240dc34d01f227421bcc89700060e4c1a683c9050600cc15e8875282a1d9c40d891b015a0de24c8c269121a4c2a4c4c00313f62b341da8a528bcf24342da454d8b5e0d4400183930d890d462f3834d0a9a03e42d783510d4e000c1c9898913ee551496a8679018a58344f6498980060eec28c45e786a2179c0018a0b076a298a2f3c3510b1e000c1d789ec8a9b0d444c3858f135d0d461a685af0d4e179c2a6899f132a262c4c489b50fbe27e40ef834d0206168c001839305220a3415b899907b622a445091bb234e4fbc0c683090e6e0d441b18990931316044c5454d8a32000c1d78ac9000616bc1c9834d01f21a9caa2854d25a9179e4d885188b5f000c2f385af13d626241d38aba9313000c4c483af00060e9c55449eb8bce27ac4fa8a6293d716bc4f5430194920c0452f49eb80060e8452449b1874e000a2d7c5e700060e4c4f885af135e27e44f545af93e2000c1d789fd13e226c457789ff14021a642d74a01850627dc4bb930d15b127fe2c089f08b5f0d3400183930fde16bc96b49fd8bce2ba24fcc3d3110527c64d885e7131627c4531828313da25c498649f18bce298c4f889f580060e4c94f8a4c93e317b400149b180060ec42f389b093d74a7c4cc49b195d22b244c4c00307264a7a2f3c58f13122c344f58b57141e000c4fa8b3f06022afc3b381df0bce27c456a45e79362283c12d834d0d62168c001839307920a4414687e3074a22a445091bb122e063439b85e706c62a7a4fac9b1141e096c00183930eca27d456a856125f2031433c960d14cd27d600189f1875e299a4f5c9890b02299a4c4c58d051a27acab089f9131127ae4f58003051a55844f883a713ea27e6250919a93eb0d3407c8a21148228948a880c52c9127c6ab084a1051a466c50c49eb80060ebc28c49e792b2076a4f2c6090d4101de03b8e3a8cef0e8499a40c1818219dc16f49e1822600ba4efc2692c9d27761c88255061648fa4edc0e52855275e0f0926b2826450a4eac84f08fa5a124e9c1e104be3bda4e8c48b04d2498a000c001001a05ba25bc141096d176e2f185db0cad273e2f1862d0c5601ec01749cb894a4d4a4e3c60323b9271601a94788c5f18bcad9401b8036554a4e1c01b2dc126f600d938088ef006c23b49b780365b4a4d9c01b1a3126b600d958c9357006c99949a98036430a4d3c01b2bb1269600d8cbe9347006cb4a49a1803655524cec01b2ca1265e00d96109327006c6dc41f5803607d24c7c01b233d261600d92469307006c9b2497f80364a9a0bbc01b02ed25f600d918692f7006c8f1496f80364cda4b5c01b26ad259600d920a92c3)) (q (ReplayFast.packedGroup 6 0x1f142d785131dc216bc18084b12a5653c47758e9f1c0a1bdc414854125250906120845306ea54ac6fc83011d1617e42d785a510090dd612087c50b5e144c2298ee084831f142d78513048237e4044952b1bd9090618087c50b5e144c1ba84251d1648a445a8929101221f4a7888831c6a1d541204883860248a445c885b248a3a5c18087c5245222d449485af0a26239474f84510a9921f61808e8b0f8a48a445c885b0b5e144c8b08e2a884b3a2c25880ff084a38aa404cded096253c46f888e51bc520168ef88828f8b1f144028ec508a637a2402d4f700fd1f163e2807f29ee3a2c6d480c506ea3884212c42506011f16180807f0b5651b4762880508a637a42288ecb0f8a0ffa402c30107ea0c7c269887c8f8b01fc2d5946d1172216c9228e208b5f16942d48d670b5216942d793d28ba301b495d45af8b4a16a429b8d6b0b2a164c2d78c3306d634d42b1c39b253d0dd618083f5063e134c5f984b106e90c0673684571cda112c3ea87c50dda39b4180845908962fd2180ce6d087e174422588051dd63b9c7698ee30bfa198c2b183011dc117464048e6c8ac72014736844b1dd61bd422c8deb00fe53dc762851309aa174474593f90a1238140a0803b0ac612d22e8ce6d0896201477585a90eaa35aa180c44b00fe53dc76283e72a5653c4a8f84ef1c0a0c0474f8ee327f20a2c74584f90ba250e2440c88122c12306922803d110122f62d285a906ce4f4a456cd11053e33ea415c53d19ee0a7c6874805918206b425888ad1d6e01fc40281cd1c3e3ae46ff814117e60104a21913f10ae22f4456807f100a3ae446081cd1bfe2fcc70f81ad09623adc0a09443105623842d5946d1d56102c19d8e98918322b403f85a50b5220149e98eb8917b3a2ca8c80fe915b201c03f42418b024a4a03fce19048201fca47920e90fb12c4763455790fa378203fc24100fe20243268dfe80ff370443e824100fe115c736407f80fe20246f3407f80fe202475f407f806e16942d4924510b220c440f807f03fe1654068800f02d206b42ab407f9012491442c881f1062180401b85a50b4e22b43bf859909a2139c75b83eb028222f47578a39295e01fc0b748bda9ea10ec72c91671d6522b6922885512461804a1d92b51cb2198ca7a8eae910758f477084b129e23bac4148e9e90fb116473694471c3121ee132873b260109061208e868ac7050437a84d111d2238441989390ac605ba43ac1b5105121162d485a719c520fe715952b1be50c7e5f9831f1d823834269952b1de90c7e5f984df09aa37fca958eb6849f00dc9904241863e093c2d285a90482538c9e94839806e3732414c60328c1206ea788e56901313ec90748078a0e4ff2402c4fd1c011da603694c48daf00dc02d82b901151b5601282e08d8b13f490744258bf6109235ec5130c9e2304a0346afa9ae3b1a341c043246919ee02188088c9f144c8bd46439c1e38cc7108e1f1bb238ac71683ff0a2622f2311c1d106d917b60e6809c8bd31814a8245af8b5216bc2f3c53d1ad916be2d28d7a8b031bd437b8427884e38aa2b3c5a90b4e3a74a6b8ed68ac74f74392454d8b52169c75194d71de1146614a885710aa24a449184b38e4e173c8924427a9e2386a212c2bb25d10af615e8c3c87db039c8bf43bf857638621d4c2831b050e9674e8e9f08c63a6a1bac0891bd90d2e0208f1a863f16942d4853686031bcc37a86f723e63a8217fc01d01310b262a19206858f1fc49a742bd97ee30a215bc6890d2217c204ac015003a02f404a81d32d250a0e24384891b19050e3f88697132e1bb2078c0f11b2632542a28bbc81e32eec64f8547192102b64278e50804f043c08981768043050426d84b4800f28a41a680f1004e000c148828d000e00841d783a707762b144ba8aa913e61f8c8a188a1234e02b4542829f06e60d048008fbd0df640547bc86050d5e1aac40340ad80060e4c148828d289a0d9c55a89c9158606542a0808325190086003834d01e203e401380ad08c2000c1c98291051e25c45378a4906020ea41d0859f13da12cc526856103c21f8c1d28023018e03245aa88a91146227c49d923124d6210c40684dd0dea40dc32191be800f03c4013800306de001c0a181ff078200841b582bc80430d345148143000e00640ff8003004e0dbc1e08021051a0a0c14f86bd1e450a0e0a1800703fe000c013836f07820d945224143800e050c17f89ec828728a4078800705060d340418143053e17a20a1c00305220a348008fbd06e60d040a185e88507000c003802706de0f4c1e0829100420a3400c828320023ef47918095035a05f42f48f79063e0dcc1f690148507001c514834d0042006414f82b71e3a0a0c04a42b794520d3414f80f104ce001c001839305220084147801907aa22a414180951e523cac1ba8566850706b42f4400794520d3407880f9004e000c1c983af077612cc0038a1513ee0e9445288a9114221a441391a70506047c062960d0cf21a6450786a72cbe0c2431d82bb12310a0e1a6800305220a3492f80830c7626e41b389ef053e0dcc1a082c12002050e80a8f79063e0fb2003c0f100060ebc1dd84b314520d3407c80ad08c20e4c1e48283051a077c15b842712ee001c062937124da20ec41f883d03c6224447c910f108e4bfc683811f02860b1c02c8083010220144e688c706ce) (q (ReplayFast.packedGroup 6 0x186301803f0dee0f9c09f84e5229e20a432788af116a09649258201026e24a49d283250e4e064c3b387dd0f1a43fc49d8be900c2211a335c6071efd193e272890310c239c2326c61b2e26213a325c3d1079e22b4004401b8e5a006a321c0bd03f9037e2a380de8a271ae43fc83cb04f6042432185131039190e95093350ff20dfc05e93b88c5f02f412045cf8ece0e6435d45cb9fba429415f8f3c8b5f0c34b0f45ab8f9e18cc17e841c8b531cd42d387030e0a1b7c37282528b4f4f1439a45a58c020a52000c00113b901de00080768b3700043174095800202522c0c0010cd5159e00097168aaf00043c9436180020d822a6c001295915060008e308a2f000489544b9800212e228ac0012c4d144e00095068167000405944f9800258a2258c0012be510ae00095c2884f00047a4440d80024a2a1fcc0011c9d0efe000870c874b00049d84375800225f20a9c00102a50c7e000896a8623000492b430180020c42105c00104150a8600091f084ab00048a6414980020522129c0010fb10906000825482e31f74ac4413d82ce5c6a044c25d072a5b9490e407f800258a4a504065800201dc20e405f80020a343c787990d1647c42f84021827a08040b840018b5601fc18083f5048200042ab80c5007e0224a368065004219e46f98e212a561934411805f238a389432188af29ea174489394491c2100860328e330042193403285ab00fe00042ab808928da0c04120803f088a017c7108e2d107e38941fc8513014e118c45788011176103407fc5cb0859019618086070aae00fca1b405f80020c0441f84d31c5900866fc8001860203fc26d92e500be1b1418080ff09b6010c01083f9115e449c223844529ea12ac2d5807f000251b41fa8e110c8638cc6ec8e7f05f2174202fc301008603fc26d802107f222e442d84470846017c2a08df1248a38d2010c0ff02820c0426d805f0b5601fc000946d008609041f285a50b52169c0328edf1b6a3b3c231802107f219ec4578d4f1a9a352c6a88adb0a2e164c37f8a2f1aad0196362830101fe136c2d5807f000251b402183f9115e200447080651db63b0c327840b1c8a1da474e40658602010c07f84db07f222e442d85ab00fe0004a3682530042520c7104021860203fc26d804307f222bc47088bb10020904289846300ca0082129c6c51d0d03fe02f8e9709623a0a032c5cf0b9a109a02fc05f0602180c02184e507fa22d449488b910661c5c2d285a904a6362cb1e405f80ca0c04301804309ca0ff445780ff1cc60c04301804309ca0ff445a8929117220cc4578137000218ec03f807d0b4a16a42d386f7105204fc28a8903064a4a4c39383c7292609643ee805f220e513c3298d9481ff22ec40085ab00fe0004a3682410b52169c148831d29ae153476384450c12159c18f950d01fe3924337850d0c5a0cac2f840658602180c02184e507fa22bc45d85ab00fe0004a3685a90b4e01941ba83bf05121994150831f088e536218fc241090616a42d3856728a60e9423186ae85430c04301804309ca0ff445a8929115e04dc45c80010c760c7c1f286f7105204fc28a92930e4e244c1e387dd0542017ca27912e877f01941808603008613941fe88b5125222e441988af026e0efc37b8829027e240c192872704b24b22213c42d001610421dfc3750602180c02184e507fa22e442d83012906109a1bac3010c06010c27283fd116a24a445c8833115e2384000863b00fe01f437a914b1f4258f4010929304b21e1488340658602180c02184e507fa22e442d894100ca031433c824109060c041fa8e1129ea117a07fc81b1cb501961808603008613941fe88b3124622e441085ab04821694052882f0d8e033c08c8d5280030c7c18080431d164dac4598923000253d4222806505760c042fc82411c220dd471940658002111421182410602010c745936b1166248c2fc80ff00ca3c0c37e83758d9a20ba032ce8b102603fc000844529ea0c04021936b1166248c2fc831f00ca0dd421586490eaa3bec4178e5c80cb14d4000844529ea0c040218e8b26d622cc491831f00fe019421581d9077d10ae000844504820c040218e8b26d622c440185f909f2192c4e386cd0dee15321dfc3010bf219248fb84e71cb620bc77840658002108c18080431d164dac45a8929117220cc45788e10bf201fc03e81410dea452c4628fa12c7a008412c9231032a1b62000ce7700023a2c18f83bf1b4e090418080431d164dac45888d9116a24a445788bb100217e427c831f1b5203fc40984631c6a10442c0800b001a0194030943925261c9c215867b0c9228bc246400184820c040218e8b26d622e441988af1176200427c831f057636a407f881308c61044005800d00ca0184000893d085619ec2e7825903c20c040218e8b26d622d4494807f00fa166c74b8dab28724dda2a0cf03088a3b7a18fc31f1c3110969ae914e86eb0c0426c85f9245222e445a88331252094a18fcdd506010906120807f2a423a1a129c30109ca010c0ae83f50b4a169c255914b1f42143ca9b42418f8a16bc289824106ea3a0c129830107ea12c418f85a50b52169c8ef865925621b8c2678139197217fc3018f0284a70c041fa8e8309620c7ca95845300fe1f5412985a50b52375c7068845007e1bdc925853d117a14346888c851bea0a7c18c8cfa86eb) (ReplayFast.packedGroup 6 0x202253ac7e917cd29ce25887348a2b1454b3e85f084ef09dca4b85872e1129c60258c4294df156c2c3855894071d2431c41a5834a280a536c041291929ae35c92d094d307649f14a678126448c1b58a5694cb59dc7a74a61a3723cba52fc7c129790e461e083270721297613b855a94b7256c4ac836c88ef11dc0e1837e94b34f046234a49a9c2292252bc091130a29563ea83c094a7174c2ef8734838b0b7c05e81c52781294637f9240949f1524a84420baa1a118c10546b184f64902114c1030d6208a2334c669149d1dee1e083370ef5293e058846328f65432525c3110482070cac94a49a782256c4e64a45948a019a523c06f2b250b7633a82dc8ed31fa43b44a45a4ea1b62521d68d058621b4435889f114e0f6c50a955117c22eb49188bda947731dc0558c8886ff026c9e0831106fe0b6a51bce39289928d69e989c72d0a5132517c54f277928b67e59063057e3cb2387c70f0a1d288e314874e944302f417082df03e61ae44d649df8fe21ea21a5c61f06951dc67e58dd520ad1a1e343868f0ee2277a11ac7f1046928762fc85f520e928660218f6c942f13442ae8f96942b2f74b338d448353180490b40c38486092c0d281a90806030a509c19328664f3a508c24b0d020c62507c0bd29852836412954b0a65282e9ca9130941315e49654a0789ca52724f8c9f10781281605e82e0940712fc2964a01a41a2ff24ffcc710ece32824fec97f245d1d7e3f2875e93f71f9c3ee8da093f3180c3038bc91fed27de19b834102b527d6315967c931305ec0174977acb6056a49ac9591269034e0928129008e2614069898888ef25dc2a043818cea0e0205cc047017211dc49981530a5d1dee3bd953090cb20549f8468b8d361a2c3a5438187020b7221ac43510c927ce11f8251025d27c619b839090c71efc431407780ee107a4f7c67b055d27b639e83d8884f512c11e95870bba109a4f5c5fb29dd277e3a5825293bb01c415a48bf803a22fa4e8c0770835273619b83629393321463b8c8f2e0232224e3c5352c3526e615082b4936b0a041b6835d048122fe00988be93634ca43a485f0935f2db45c58ba12aca2e9a3d8c26913be1ec4723499fabda15724cdc0eb00a526661328b60932f2e7c2428ba0932b15aca794991843a16f4140498b844a027a3a5c74b0e8e17c24c4c959048124c617c834d06160b5c4984987ab320c524bec44d026125de1bf82408f3f1e543cf825292eb08fc128813492e3030422f496d84da089a294d65b0a5125ae0e081cb048124f622586ea92735104a1549378006091411e89a7044d15d631a8574926b07cc12048bf803e26b2248d67b05c1086e10d8211048101d605b807526cd0efe03796851c790dd625883bf068d08561b7952c841722fc2484075816e082c10a807506e924c64ac85668feb1fd4b77492b83a6070c059492583a6070c120492184f604ca0eac275026507160e281d50481247e034956892370f3419680b3005d0f8e1f1885891d34e2440248ad847e094409940c3818600ba444c8e91701185e3e087cf0dd90f8e01d8831103e4f1a033c8cd00ce185c03483e301ce222400e88bc905f04fc8274617813a4fe4225858707c62334306850708ae13bc2ca843f0cae196430b86270d8e253c1b3882f1159240e8308f612142427c6159094915b4204848900b2126422c143881a8f270bc41bf82f687c7112c456815d27f21e4c04e81ad0b0e141c2778b8107c623a64748cca8f274fe427d860d119a019c035809100d2112c22c93d127f21654a36879308ae240c32c49198cae0db431496b29207195c9e986270c52253c1b68363064e0cdcb079060905f233403380691112112c31d807d1aa60b1c41748e9890e334a46ac6052471233631686ba918f00f4a5748c19a62122469d48ad918202740ec88ac8ed31cf43b448ad918202749fc818328da019c0358793115a4fe47c88f8909de10fc7c789451f15230622c88c0918b59ec16f48c180ce112c048946d00d61e4c034860d02664f4413d86570ab64f4c3148f91067254041b64793a7f218343c9865709d218a429948bdacf6196434c94b0915b112c7c6850927f1222689896170631220e5c38d21090e34921c3c38705c121f614f87e3108b24dc1ee482f905e20fc42288470dfa21865bb84871901211e5c284871a151bf614f86fc908b33cc5c1483fac9a2e22417cce119122e5c6888d5119f634e414f86b11c15208e5ce8d57090e35ea40dc66307d217f437a916522b9204e05388c080cf019c28393f8901304cc764815b12fd019e32c86bb0c5a189c2f185dd0096026c1dc84a5243e019c34c80e701aa1bb476480250f7e1f64b0183a725851f6619b82f680cf0ee4025809b03b24f8c35d862928da4e2431684a50bc609d43ec812512fe04e421f8067100b335c667853d19a5019e80790a11fae41ec7b090830c0a0f9c0338a388fb3116409947d583ee1f160f9802e86f312941bc46d98c1a1e6402586d908721264240811301311e6635b95ac8f2759f435d478f893e44ca3c6c44929d11da614f88888e1b533cb40470582ea05fc32a46ff84ea042412046fd858622348c546d9adb24b62362d2010cde117a35dc60d0cad1abe30490a88cf701d403882408bd313940208e71116a24a44578137027e1bdc33585e9284e0c8a192c2bf25d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8d413a8131016648bc08380e1005e11a485f921f06f2185c31d817503b614d40d294d30ed10de690f823506d602e41a886e302621b6c11a827508d243640d2435186a20d9c11a4351846a02e430c8351053a002411a82750172272c4f7435181724aca199ccd3015632f2179c6b917ad069654b8cbc817302e405a8379017308d405c81c306ce4fdc11a809301220ad415785dd2542288437f40b9846a29a411a836b046a0bcc0d280b906ce0cca05cc23503b209d404880b9038627d4a6a9215094a185a199c63b243e1da20d2c23503b20bcc0e68275012202e454590bf038659ec2ed92b101262ab440288e9034a39444db897f005e182c1208a67153102e62ed810b29d23bb424f96f5098649cc3e087c701710bce11a82f30f9e1ad435b81d929aa0ccc9f1880486670764b4842f386665bec17943338f8e2072179c23503b24624b488aad100a0bcc0ec81c30126024413a85e30e9214bc25f897f005e09040fb8a57130a574a179c23504ea0764b48880505e6535425295aa85e75bd43c696fc84fb19ec15942779eda0aec7bc4235894a08d428983cf05e61f3c35a86b904ee0ccc253827d0262553c22392412d3656dc66c83652dfe273465e8cb7072e29ea199c4a504ee2a8c17986b70d721ad428983cf26a60ccc13d86b100ca297440c433384ee2a8c31c42778a260d94197859127820bcc33686b925a2144c13b93e306a2011c4ad833286a309dc9f184a70b22144c17986b925a219b45e783339df22a7a13bc4a505e61ae49e0832f0b22144c3e792d10cda2a8c35a83cf0666011c094812512b6292c1be8ef92dfe18ec89b8bb103fa09dc2be8715154e21ea199c2f30d72164428987cf25a219b403e8aa30d6a2f3c76483631df25bfc4e6833b06720df4a158a450ced0bce28983510c760bcc252813126a6553c07280d701c243641b28aa32cf6176c4358173071e4a8490f82ab1b5e00bc199896f07260d044fb897707223944546439195464d7c25f8714871f1294289835105e6553c09890d906ca2a8c435817301ae03949a9863b118a12744278391071e2974728960f151912761a884a505e604c486c851306ca553c551886b0c2e127407289cd2dfe0d8c19d8339138121ae2ed967b25620f3c30486e1242a48343a5970707f22064b7f957b0ef912763069275241a2a4c40c42f3894a0d4424e85d105e60a7403e863b231e26844a786ed17621f6c55182c310da21ac48688a70b660f7466249a186a21274356c62d24291276252807d0a260f3c55193c10b220cbc3568617129e059452380470252564c07289a1149201bc18896ff03fa55ec728849d20c1291e356894f02ca185c1a88aa3148a144c5e78ec9139a0d8cb7f833b0672276c4e0467794ba19da4e0ca17133e308ca928ab11991267e7e592e520ad1ee683892e51fad1ab61a885130dc25c1c1b2860908ba144c197967b0e964ac42c88aa3148a01f45e78ec9139a0d8cb7f89190672276c54f86778a264f8c72896370e2a127624e8bb10d590d462528aa306a2462497b8639826233646698cbd2aca039460a4351894a56ac1a88677008e564ca70806f0c7119de28991890dd6218cad592f70dde19dc1a887b9278204645e78ec9133e5384156863700924e8c4ed838f2a8e583c54e499fa3124bdc5518a9b2d211ee62c893c10bbe174c1c98a49009601240238bcf1d922734156863727460e4455185951c7e29743dc8a7f24e2480c66d46ad984654945e186ad199120568318f5b1f9640e40528a908d5b1ab4661471594fe480c5404351a5ee1bac43191890a264f041a8837d257e538495092a5008e0b8476495b886fb2a8c33b86eb0a265a442ad944d06560ada1a8d3c123124bdc33b86ef0fb656ac43186eb00fa144c1c98a49008e2f3c4e692bf25424a94170837d06860adc38a899f102a28dc6678cbd178a0d4466b4677800629344e085c514c60e4c9d74513956e32f499a827b0a260ecc52386770207335c6578ccb1956336465b873d0fba040c14f8767283d08d634a8234956f0f4c1b64ab58b220c7a523d6f51dda291c2344ab384ba0f72558cc13155f0e6465a4aad999a334c2a18cd695570e5465d4a9799a632ac6578ccb23160a7c54b4aa98eee277a553caa7231622a4486849d2426336206fc25901bd2a9eabe8cea954b33641cd8c14951b335c546873b199d1da666b8cbd195632bc3b48cce954714d49f18a8e954305fc0ba802e953f09dc5374a9d951e4f0485c901d1ed23f848b0806d007a2164a59881f28b6410a54dc53515052a661a381f7066907ce0f9898e952f46a493b48e98a6a23a254ac4d10ab92a4e2ad874d2afd2a4601e888094ab313c62e8bb518ae366462a49ab93562952547cc4519ad2a3665e8cd72c623052150c00905412a2e3e98f991d0a51b44744a89853e32ba543ccd9178a32f460a8a85a35a3332541d55d1979226644c915a94630fa45184a8199d62f2c6748cdb2bce3062056c0ad289929fe6628cc7178633249788cc090f712746628cc3198e21ec5e14a7dadfe0db249ac0472b2624d40174a7ba072417480190590cd2416a0e2d587038925be1c682d712dd15c61c292fc83f3177c0fc8571005e07cc41240cd807e033432841f983f207dc3be4a79a856091c3d18557068e0d6c1b64a77868e4ecc19a4809979e) (ReplayFast.packedGroup 6 0x45d4b21805e897b0ca41b6806d055a02744e092ed257e4a94350860f223e45d2156c337055a12f419445bb8b1a156a25ec36d289a29ba156c36d079e027419489c1051a0d7c1ae879f0e8e1a7417383a70d1a193415692bf25a212f42bc85bb0e97209415044bd8ffa21ca156c06d051a42bc1569279097a270a3a3c9c125da4afc3a3810927a20db41ae835f2a8d1d1e30d88648e573d747c38fcd007622022cdd279109d124e249944720d241ac802906d0cd240ea2abd00505763f32253d073288e3f6218bd3f700da4fd408483168653270432c8329013a04641ac432b868e0124a8b8a5b065511a684e8f6120e2420c7eb803f014e2202194c32906da02749e881090b0e15e429d91472d0202b2207c7470bbe4afca3784a706c5006e3078003079e347400d8a728653027408c832906b342747b08fd7007a2204053844521050cae4d687cf06c50ca6207855706da0ca419d834505da1a7c9e9860f0006451ca2680ad003650a2194c36d0be6103c00185570d1a1a743a5832900922072194c69d06da1a344e0869f0ffa000c1e78347064e0d6419583290be211a4b3e859b236a15f43be440f8aae0db41a183370682103c346869d0e56012c197874b14911cae1b683490d173c644e6440f881e155a2f9ca71138d103e20793d286ef213c31b8376881f0db4207869d0d1a1d2c19b82e71ca23f0c05692792d09155e1b683cf13822a3c2ab833b0be61cc4395805f289a5a4452a45f38c1e0db41e787fd26561a842ca85811fe20d7cb4845578be6000c1b683cf013a20dc34580b50aad20de547809d02320db44e087fd13961f243e7835f2d2220dcacc95bb1fe1272e1b683cf138216043508611086e012419c95028be72a3c1b6834913820d0c19b8341013a04644fd835f0be602d44e549fbad223f5c850905114da3e422f9c7fd079e0d242c086a10be618444e6cfd7214241447c890711f2e010473d479f816a1e7a4e5c3cf07561e7c1af96912b3220da4e0c0b9013926f61a182f693670ebc1b6469b8476089a03ad44b00e904f612c813c80bf1a6c02f424f857e093a011c25d00451e3e131878e9363000c4d949a5800626924c5c2e51315109e18584268c9f010c327402180760082153c7e9054d26a69f589bc8c8b17943224961930a25824d1c7e513f51b6612f921280cf1b6403346ff87a21bfa164c7e70591186625091e4856f0adc30c8006930b563c00342a1853a0a824c0c63504a516862d0937491db096c5aa48df87d228e246cc3c91301008e2cf80228d9f1f9436748b189ba3fd23c7c6a724fd19c63f2928286c30f3c1b045db878e3b522d9c1572d4516c600189a2897713aca1444a784861de200dd17506160ab400d44a5822e090224fcfd7288e41c2249cfcf1fa23ef47e986691f8d025605d809488d358dcacb44379f2e1ee217fd07720963f344768f8685a71fdcafe419f802a0bfa0b2d5930b2207f418840b9833e129c05c92dd01721a6424f819f0fee1e3c05c806701ce02e40cf84a70fee1e3c0b28da5020a59742bc8670833f02e407384a501724b740cf849e858f280432b419f894a176c2348bcf130a185c1b183cf0c5a3b240cf8591130a2f3c2348617079e0d8c3168ec9033e02e453592bf25420b1416891e705a649f4522863b135a00c495886570be6124ca368469130a2f3c30b80b906c629ac4a782f7058e12ec24e898508d228d45e7861701720d8c535894f06820d0c1c9965d130a11a451b84372c6e15ac90192711a6512ee52e8468892726145e784690c2e02e41b18a6b129e0bdc1a0834307261bb43ed82c7053a01f41a481190d8e118477694e926be108c2888a170b6612ec29085b1092641348498885211512ee5d891470f7246d425d8a428b632ec405c85350b6116ce46f88d910b622c48ad93588b6316cc484890510d2224416185b0930b02e40738984934313bc26549858bb61f6405c426f84de3b24098942b27822ad225ec55b097a15724b7c55b2cb6525a499c5352cdd05560aa8240918b322494f8c7685a702e416992a0917b000c4bf487b980e323c1cd8c7690db0eec43648738ab60e3c3e48a0c90db26a4b0a4515834214549c4481d813601bc52c45158fa614521cac395103921ae12e963f2a361cec6344395984a0e6c1ca8c74903b30446018c04893b35ec61b8d39274e1272286ca73068d127661b92ff1a4911a624f80b901ce129424e84690a1a487c0ea8105117a02e23c6c64b19111da669e85431a651c561c283468d6324cc2974687872a34a233bc82b0cdb33fc14f8d148ca71cec9d44639856217742ef954905c5186605c80e72c91127e252849e8bb71a6405c4469894a11a224ec4a5093916c617b82f107260e9c162920318fe31b497f8c048a271f848fd85b4893b02e424e9604893f581405c449da78211a4286921f0172039c45e4469a5ba02e21c8c12d024e09021c7c9b104a50df61b382ae86a30f3c3f886870dd908d61cc8652834b2f1465792ef19a502e605c8c50833f067c13a867b0dfe0aca05cc351017208d40d2862d0d02129414e800904ea4d4c52841a5846a0d9c0d243799f9616c480141a5894a0d442ed92b106f202e490f823504ea11a40d68119245e041c85f81a5129e25943068cab195e0a7c7919013200a401c43941a586a2176c05c87f32a9e)) (q (ReplayFast.packedGroup 6 0x564c03580e50be61a143e0857914fa05922f9c01b2b2601bc04e80b90cb2011ca70836d138e17ca17fc2ff02064b9450c42198d9a3e52107c219041e090225cd08d097242720aac043246d05460a881548be75a44b3845cf98a243ec66b45919f964bac82b458989c2134c7c745578ad6132225cc6cd213d11de8368fd32126367c7c6430189725374180446f85764052234c8d3200105360a69658884b132493843bf877e3e1a081cf19020504b6022812c8527520c0968292877f135c837431fae324eaa17ed27923d24472170cc8f18de32242e78c06855b0ebc17b426f8cea4e4c38a82e0834b43347dc84e521e504b601e80411e95040e17f92e507fa3f74a318fc8816b1f2c05a89f0815b01bc23740a58b123f6a04dc2fd28b1006e056801b05ee164404e80ad0006270403e80a514e2012c04d94e112fe01ac9e88659025a0db413d892107c2120c3e0957f020504b6547865915261e9a052c09d04de04b424180ad00fa02941b291d107c22a3c0d240a584de027408c93c1138219641b684a3151e0ab405280c105b611a419394991a5a11da052c9c1013a09bc2518a8f06da046432c831f093e156c2ae949709a2276427680a4863f09bc04e89c10946126432c836d055a2a3c08c806f109e106c04d944d0aae012419d8425152a10da156c127151e12641df8a5d093d09be04e81190b224f044e08659015a000c00d8ec9115a09bc1b286cb04f617cc9fa831f0062117c0608815055a155a137c0ad013a000c456826f0c2a16342c395a3150d18565478a828be725fc49045778f0e45b2238d0671f0a139482b42fd9d6a53ca144cfdb288e41d2081d3cd151e5a42056c09d065e1644081804b12fe02b49e884fb0ab9040e05693c1013a270432c82fd066e0d0c00d8615020626cc17894b10bba4afca26855b094617942ee86c4820702b404e81192782270432c82fd06820cdc1a1801b05120d941d983a108e20294268855d1a8e040c628428986da11dc2dc809d069204644e0865912e20294268909b0ab2148414484a688ef027408c93c1138219642ad855d0e9a5134268950129660292056c09d02324f044e0865905fa0d0419b8343003602b423b89b3074e0bc4a58834928b2175461084070b0e17cc7eb8f611026420a23bc0ad0096026c035809d065e16444bf94e114e24f044e0865905fa0d0419b83430036193c096868b07960ec41d08477072207f481f95a30aee2a3a345c09d1382196402594e1065e16444bf836d069227ec9e885f28c9f5b54490836d069217cc4fd40ad813a04649e089c10cb20bf41a0833706863e5c0528471069202b434593d30b0e14ea238c36d074226cc16d428990ca193439583e5288e3f1c7e48fdb1eda3f3c14486650dee193c414816710990bf61a0833706860274365836d08e2012c17e44718b224f044c289ad0f9e292217ec01b05fa027423884a3013a156ca26970b14b911c604e84a306921a2c24c8a3485fb270432c8615069202740848985179e5b5417e855b0aba14443a684d1149200c452e85210e564b947ee8fc9110a3f5217ec34902121a2c9e991b5146a2cd436186bf08e20bf23dfc99508bd1cae78c90771f9a412c44c8f86814b5a742128f5d207602943954425a5ca3d3c7ee8fc71eda00fc212945a8e5f0e6c68d46a19ef2401426d900c8c4b42cca238fe08baf0a3c0ac942305aa00ba1f9c3f31ed9155e7ae8fcd20760d6431243e38bae1a821cecaa519790d662ab9072855b0fc4a2383fb1e9e3f1c7b688b9014a080ca93401b9382196400d8365013a09ec36583d3055a0ebc6e391c70f7e0d6422880031d9204cc082946f071a1de419d8339065a25fc025855d09a20e74b4e435980360ab41d7809d238e1efc3e080031b8e1b2c1b293f504f604641e983e3089a4f04a37836f06b25a348da881d27c2134401880492d3a155c1f8872e87c7000c7648133020a51bc1c6877906760ce4196897f00960f8a156c01b013a1b2c1b293f5276e270497682ad23a2351c25193d10742115c22281052a5a4fc424942ad88a20ab20d2c7db03490ab600d809d13821b2c1b293f504f60f2c03e8ec9179e376caca82ac90cb3f7441bd44720ed08d66068ca5193a08d4639479fa182511c7f643e38c9a12f41a38f191f2e0cd41b7872f1eba3f347c3915b04060f8a3a3c99308fd0e7632684bd068e3c6419a836f0e5e3d747e68f8722c2080c42b889b07391cbea2383fb1e9e3db445c8203113a0e72326c32b1eba00ec7c3432ba88e0caa2ddcfd3081f511c836432b807e3d3a156d021279907169ce898280370db4156801b038a4f0404e869d08a2000c7648bcf1df20ca4a37897b2ae50ca6193838d0f925bfa0e2c01b055a0db404e832913824f040e280b52ae64e8c397832b067251342dd432b8cb2046440a80b514f2583a0e2c5912782006c156800306da027419489c1038a103c024833912fe51349e8855a838b000c1e7866f2a1e0714a96860f064e0caa207c2ad06da11444e08659013a046440a8003079e0ca4137840f09fa4caa207c347064e583a02fc4450925006e02f869f055a017c176832906da0d5c036809d13824f0488f91750c1e006c857840f09fa1cd200dc06d223e45d43fe855b0aba006c42789d8897b3f2ca23905680bf0db41ab806d055a0f3c19484bd223e) (q (ReplayFast.packedGroup 6 0x3d745bb837d823a0df234dc69d0c6a17ae17382eb072619e493c896f0bd61f14030c39306820cdc43294471e9e384c70b8fc91eda01847e7466f9fb2367c8394635846a00b411a858f0d3e12f443d8a6d0f8a511c78e8fd90c922f7a286d4470f8913e66b08c830c92357a074c2cf01d102263f1808886fb2edc63b8c8b0f1e3182186c03900863c4211ac23505d25a2c186432b8eaa1c82186c2350cde0ba417382c5061a0dd43e2869f06560fc434e83fb115e20041be843d86ea1f14209c595097a511c5368fd90c9233fc69e936f17350df616283750f8a1fcc959884f051e1ff4209855d0aaa071c0eb836706fa1f3c29989ef003a18e2209c84f288e127c7e78f1d1fb214dc02e861d0a22104a1bacc7719162ddc9b78c60861b08d416882cf07a20b9c14786790d3e1ff4286830d09f2134421e80790c6e0dd221ec43d2756354c7d3450da5664dfc34d8a7889f31a7434f87fd046a0b3c1e882e7051e0c341858a7309f214342ae44f989f210f49d58d532b0a4c7221ec4a9087a447227cc3d12b4218dc27c863486eb1ccc1ba89c28f8b3f3483982bf1e5d14361b381d103ae1ff428b850c8e970834524423588ba08d2074c2bd0979036606c80e9005d1cbe1a3870d2135166e4278fcb1e5a00dc7e590631e5a506482c4235ad1608d21bbcf7904063d5211ac7c50e961cbc33c82ed07260ef41dd8341074e114423b8535046a29e453189e124f2426c95996e3050711ec23c81131e8108d629a8283213614841bb92b3135208d42458ca1181631ec4ff833125f10a0e61f89af14fe122c14192b30b36360a53dcdd520d1129633d835d094925be93c968512c24e84189474b8e961f161a182ec8e97001c39782ed077a0eec1a083a714f60a0434e868d14fa49e43fe855b1486156c1b68fc3079e213cabd896f0f8a1d2a53ec4a91aa611da53dc3a707760ef41c986790a9e0d9c3fe8a79139249e495982b114d60a842188824844f091411e82268e5f0bb4397869f14f64acc1b683bb066e51344e44a7badd20bb41a1872f06da5a2c53e884f138e10da397c2ed07265ba496092db0d3e0eec1b3872f0cf229ec33c880b17ae29e4535843d08fd29fe64b8c9119262de463c968f181129f61c9867914f749e453cc5eb0952354c538cfd3211e0afc79a45e1851a1782397d2b313c22312343c97f25b50af615e86870e5e0dbc1cc82bc94db34ec6bf839b187129ae42782af17ae01c424049e196ee322c2458c889347268c3f087eb1b45043e08789e08b9350042e44a039326280a322c3390c89145e0a88516933b26740ed4a03882a280a534cc3b0a7230ca10bca430a5d083610b820d0481299e302942f22b50eb61cb83ac8c7f18fc1b64a639aba34cc6af826b172129663d686050bf6434252bcb9d1afe12246ab474b8e960aca440cc65191e301c4408bb68d0f1a1c69f4a5597ca320c0418b9094a3068429787c10f9d13e627c89c2949b19243674a4980265b1a523cc91015631e23e7c7c90f9e0e3a05fc157017d290e3e487cf0fa60e3a18dd3ab10160c6a4cac36700351c3638694228cff265433f43879f7643247da84d91f4902f605e83868dab19d41c286d50a2d28e661b8487185d231643d88c48b631fc42d886ec946b3d6c82e811d1e5928864ac807a942f31dc6468c65191e301c4f68c828c5f02ec3174a159cd2375470a4a0d8b8e45ac2d24a01802e528a4fdc6632569226644c845e93b303ac06d8958838307044e6c0b326cd272e65e8cb7072e33624e0cc590156313a4c2cc15073232da332c66513090c9679a8fd3211e0c9483649a996ea2decb788b7c907f20fc69c4995a2ae0fea4c4c25b16c926163008db722b525ee25888e2838b1ae40e249718306234a499c0ed00a5248635c89a891b32e446ae84871a95234e30693fe913b4a5420c48998862166210ecc270439221600f87c48bd72ddc63b8c810bd6322a440d5dd191909f6150827c90e720e4801486190c23222426d6351e39207623f811325751b0e1fc85f086371b0c08a831a902b18b4a1f47c5803a07f433d47a78c1a433a3a6c2030d051ca69a58bec8e470524ace45c98e521724391473383122622395cbdf010615245cb4635a28e202c295852d0c6a550a38ad71514290e2e4c9847885af0e2c1c682d70f891b1612c88d8843b087468f83991a911a2e3458d5c8bcb47a423e43e38bca0f8a35fcd3d0c9234ea34dcc8f18ee0e5c637468baa4a34ca327c4ad13ad18566998d63073630c22f9c72d0e6625ea17ac33705e915961d3956687c33ddc6e9437f85760a521a5c75506950cbe26f84d521610c9e66f8cc10736305a10ecc27185904b6096915a84170c9c79896fe82cb07842b2412984861a6a035c21d0426090200dc06b00361164a3f406b80d6116400d406b813a006c073801b013a0cbc09493c101ca01ac8e8857907420592035c32f04160274365809d0036011ca70812b0252564c037806b2a8e111c1bf420b8036027419786cb08ba111c00d804729c2027405c812b2b2601bc03581290cb20464105893306ff1f04249837f07c10cbe04e801b01ce17cc1b6809d0172006cac9865901ca01ac02394e1065e185452496ff2bad18563a68a6e8be7006c22c85f284174234807909d20f6427c84186cd041517ce04e801b008e4f04a70812b0252) (ReplayFast.packedGroup 6 0x17144f48a251466275c52045aba7ea47d418b86ff0bba2812260c2910982535a0a9c12501ae292c0fb815303f9130613a84c112c6263a0fbc1250166175a033d0a900cd07ce0fb81f2842f5bdc10b8620898b13146bb4217842e1d249f8806f093210cc2d5475b8d925532396c76d0e591ac63b686b104c22e32125c24b02b6043a252c25913110d8e003895b094a0d8a3a6cf2b1e2620a479e46b18eda1cb45ee43f187e23f342fd9072897f009425f86b08e5f41dc9758fdc8e5b09a44cc472b839a006a394c60f14e51c865af8bac8e0b113401847038d3200c236bc4d31ee507e60fc8fd68dab0ac45eb882513011a7e0da86d6801b205c006808a8d1b361c5d284891b2113de3c384f68ce70bb4ad3437f8bf60dfa318c5ad1345109e122842686eb19cc1ba45db800e02e457741978fd6065a2ebc3cd126916a6305891880030f3400045a191d22a3a2c8c2911235146630585a889ef17f428c4455878e16821d4c4f7132e122c1d44413a79229da1f0c6d504a50efe1c383e1057e3c521bac30f2b0d0d2e902970285db1f0452142eb90164474535428388fa213c14142e39f1a424c7e9908f0696402a124c249007601047a942499ee200f47a641f99f2242844aa9094804f009c23f406188ae00c632c806100360dac01841bba7c21642018c061003607640e681ad0d3e0d9c1758343000600c434680e7134a0bb40dd83bf0d9e12f443d835914ca0fc43a641bb8036024404981c30aea0abc8fa8d1d215e1bfc3fe81f9049100c617583430676018400d836703b2074c0e181cd00621a7c0cf81bb0c1e0efc25e85d705c6115417642e3897a1a3416282e905c60dd49d98359082618522ebd37f263a1cb42ca85db12c106ee0cf93f700da0abc8fa80990c62294c00b804703761654176830b048215f40fe42eb80c2006c0ec81cd05d6018438180e7003607340e98367068e0bb42eb801b0122024c9fb82af1a3a0c2c0a882d11359175e001801b0122024c1b381d903a6070c0e681ad0bad1c0e030801b03b2073438182eb85d60cdc337470380c2006c0ec81cd00621c0c2ca80ef271a25b422284510b6611ec938931c8e07018400d81cd06ce1c140ec869f003606b47cb86cf0e0612f443d820308ba2992382c06d055e47d404c83470bbe005c023972706691c0e7cb8493086e0cbc39492e50e05124e52c87ad1fd617dc7f3445588aa112424947038d063db2350c4d10e5d00c601880610d3b076400d4313a0da07569758fd281ab0b4418940318d3e0184018875b039a070c0e984510d3a1a3407381d51d9222b4085870527e24eb452885df01aa12fc0ac8735035a10d67cb84f90de50fce017810f086900c63ad84510062183c03081d3039a01bc34f836b06ce0d0c0cf91bd1016011c1df82ed1f4e0b1439584bd0d9e0dd4a378a6527661c0c1018a6d0b0e30dc2458b6a80631d6c03081cd00de0d9c8de880b1f2e005c01887210f720cbc432872925ca3f6430f87550cda4d6a1dfc60f09a250a41df83f322e60aec35046f3a0e63e4c852882920a5175e7cb8f19086e0cbc39492e51fba3db47ec8755252620a4b1e8cb90de63f247ea8139066a0cdc2eb891b05d91d6e00d80608e071cd452994290e061de446d841e8e5701bca688e3d26fe092cafd863314a613c429747219c7a4dfc9d087208e5341cc83b8fcd06963e1a337cf97086e193443286cf02061d5433747218d360b3c1739654884b005c02484248e0b376c4e843df87be1ff20bfc1db02ea05fc34346cf9eda4b947c3469ba4f21a6a20dd5a10222045420d469b92de5a142e98d9c8c7313c4a1443bface20fcc6ea83be8c6b434c79745eb9fba405415c8f3c8bc326dc9c445db859e0af22cdcfcd1e5e20e4802411780e6045a030c65900c114fe18c8705258110f6510802e80c301846e38061087a039c2289198887b10f4224845500c20d942dd8d5313c20c7c53592b2887b01841b58061087a166c29f89e10bc2176c71485950ab914fe2cd853f0bc1166e2ca91b48a7f19e429f85950aba166a29fcb9916c62e6c5bb864929fa1524367443d80c210f44f085e10bb614fc24595288bc317845cb453f8bb6122c1b28d7d1a262fb461c89730326020c29f45db97322d8c5cd864906ca58ec527443d8cf21a7c21e85e10bb65a342f5872b08a23cd22f5cbed0e521b4a2f0cc891aee2fac6bc80830c923ce22edc69f0cf210f42cd8d2d2932114423b459b88a238da21ecb6b17322e745cb8b63173644f42a48a4d16ed0c4e32a831286fb25bc427432f9f7a4b9480242358fce1d6a074c0f90bb501860308343046a0df42c7869f00c206b419d8345097a21ec15e8a6d0f8a3ad4a2383f11fb23db4324963d1a7a35cc61d89d71b01018611a80e905d657e434f85e1046a0df407482e705d60cbc2c7867906ce0d040298587087a14d450b92b30f8a213c030443d84f211144ce432f8d3a17ac074c235005a03a216ac32f177d03a622e823506fa1a7c074858f04f206b41768635058a0a742cd8375087a002415e86150f8a0d9c43282d509b2511c4f786391fa903a611a858f0d3e03a4176463585da4acc162837486fb0df41a1863486fb18d417582352bf218d417382eb0cf21a6c1a08f050e423c641fd88b910420184a23884f1e9e3f1c78e92b306fa516a390c7c51e5e)))) (q (q (ReplayFast.packedGroup 6 0x32f2084cd3b187235c42b08d7e820b1b3466a40d7a11e3f4c79a917720f1034e094854102520e9204dc5b91f2d024e5578cc88123149c319870b0e9d019e04d817d00ce091c04d89db00ce02e40848659062d019e05c865901ae026c0e18067024a034c107800280cf035c0e681d90126024404d827513620eec04d858f00ce02e455685cf2139035e04d80e50262041404d817d01ad049e11188bd0419035e13a96630136035c49c41098776026a06bc09b0b1e09d41b5809b07760d9c0e382130dfe27bc06b41078f861f2c3d4410581ca026e095807d024e09d4083809b0f8e1a14742806701723fbc00483cf07a20f2c3c6866d0a860c6a05bcd5d19ea343437e8d32813704bc04d812b03860d9c05b82f902121bfc1a681f30266049c85a80b786d60d9c04d812b039a049c083806701724fd405b8ec9051e04141b9834303e604d4b07905f20c2135c7c2428f990633d427c8d0d053e404205bc0b90256073404d836b06ce070c13a8ddb016e0cec1a181fb05d902de05c807d024e041c03396c12d9a587414787c11f2e101c2bc959b2b4a02da099c5ab2975041622c8f96813704ac049812700ce09d404d84072a22039c2ea91cd02660414a58409b81ce049c764809a8637320c6998cf509f2357437e8d0c851f320c6998cf5186213e46b18d0d04ba21f204dc12b04ea049c8e680b90062070c0e6810700ce06b46ed87d905e20a3c04d965c825704ac001812702620c6c026817513f904ae13a8127020e0d04095431b824e041c13a812baa9e076a093c0b90cb204ac09380b9062f173c744412b825604be05c86588257112c09781cd0256049c08380b900620bdc1a180b9006206b43ec80091f2e0fba097c12701ce27ca093c44b01721964093812f03860e441b581cd020e019c0d680b9051e000c0f9960f05db173c831428f86860cdc21a41f599a632f45569318825f02e432c812e82ff16cc310412f88a60dac251810704ea52dc0ed815d09065ae448a8275296e05fa093c12f024e070c05c8031025658340fa80672c96128c2cc427f84fe3572097c0e7017204ba13fc9671a6504be018810704ea04bc17b83412581085e904875e837735cc3248d70820f06ec0ec81070172039c0988705137906ee0ec8107017206ec018845b12f906ee0ec810701ce04c42418275025e0414033802d0aaa27cc0e381bb0dfe02e432c81d105ee0bc4b4f8217077a0f7c13e92b306d65a7c29a827f074e587c129852308960e1a10bc53501720dac10b41f7980e30ec3248c38837709140ec8275020e039c09741538bca0c6a083c1d9017219640dd935304ea46744ba81ad02320d9c4f792b3020e0fc40a9859a820f116408341bb88a6041a0a9cdd523623c72083c131094602e4098865906d609d40978109020e0d9c15780d7890614d495989c0816f33346578cbd19ae30544f68cd8816b27e47f440118022232c216407f85da14ca033c59506ce02e432c80b501ae0494048807f000609d40e18067016e175c07385ab1cbd019e033807f0172054c01882ee82a7035c05a8067062e070c048807f0006134413a947f03ee06ecb079309098104d60e18125012209d40fa815281af02d40738183016a04d403f800304ea035c0ed41fbac1e47b41ce40e19f0a3f2c82b866b2091035e06b80e112b104d609a80b90cb2154c03384d1245e0c940859594826b114c05a407f816a039c05a807f024a0424128824504ea02e432c89ef03f101fe05a806709a209d405c807f03b207340e1809128fe292c059836b0686196434385930a1e175c0fd84ab0ed901fe05a80d7030602d40338275145e51fc09a81db23ae066c1b583430a1e1c3c147807e826b0dac19b834304ea02e432c85350aa604d42418067035a1712147c28f01c2279a260c98519b105362628c88816b019c05c814d00620bdc1a18067016a07640e6850f0172053401881c309a206b417884c10c860e4400494250cb20fba321c0670a1e09d4099810b0f7d130617887930ade055c321414d86d6161c05c865906ce19bc05a81cd09a206b40a6833b0ef202d4337814d0676000c04981c3039a09d4260839109e22022260d6bd1d9105360018093038607340ec806704ea0d1c2878645029a0cd4260942512fe07cc891466f8172196405a81cd03b2019c19b83430cdd02d60c180b48b8b085c379457f8c06454a10bc217147502d613a85c52cc501fe4f880b50f4215fc03f46878b260f022e2c06700a602e40e385c500625104b06868705ee139c4fb40678b2a019a3c7c60522f117d60d48fdb0bea3f62033c18300cd11361e59441230227ba10bc4c501561afa033c06703b2085cb02821700ce13a40ec81c701ce5104201844d0fb258340ad8686842f02e4033865906ce07643c7844f042e48ba3c7c06703b2171605c865906ce4b6c10bc10702120abc0fcd2b318a1019e13a8067258253ec097406780ce141c1b58003017213bc0e184570b0e164c20084590ffa085c1a381ad0fb220140fc40678b260dac033833709de024c13a87ad079a1e3c1e040678172019c26885c48f5b0cdc1b584ef03861eb43e783c08f5b13bc19b87ac80cf183403347cf8126024413a81f7101207cc1c847ad812609d43c7c44b01ce2022260d425098117162e28a288ef300241f7ce151cc237dc1f78e888edb) (ReplayFast.packedGroup 6 0x1c9e3e68df687cb1484a3a43558fda2aca151cf65023a4242100c3c70e7a363a051c4e500860f9437b813f0e4e0ffc50381550f0a1e0445788b504b2080409b8929274a4f5c9fd819325fe1cf444a88971126222c11b895f06aa028c32f82a290cb080c82b451584ce1cf428a48258a6e1a2a404c53f06d91fd67cd894d29111f5e12e943489671e1c2fe84b28aff1bdc2bf47d38d3a006c0e986848aff15fc73847cf975e2daa3e6c2031cc91df626086588e4f17f4393922707fd1dbe0378098844f0d744f740d3844e034a3afc77d1ee200d479041bb8376321a14fc29f05851d6600a94708e93177c973472d8e923c4c522872c8e931d24306872c8e931d24396cf930e5a3db23a4d20d23491cb615f82bb1e263de4358c04b03951a4e00f80170131003602088d52816003442c43eb90ae24a442c80410dea1f5c29541e98ede07a2128c3eb0ebd02ee12880ba83831d640e042db8fa60b6a0bfc55102fd12fe00b84be851f1fdc14743918e920e42252c6b10b5a1cb212fc25f094904ae349812a832f09a40cb442589a21092195c5f706551f2e3ac89cc8f8f18ac44e42d780060b5a3d6c0e702660bda335d13d0cd646cc4838679058a20f44bc82f08dd31bbc22886e88f5318bc16f47a18af2321a3cfc7e50fbe36023cdc25904b609745b041338b3604ca378c6f106a51e3627f95ee85bb1a5c36d941b242a19dc3168777130e0b72319c0b92b2914b6297852d0c661072085c06702151df601b80411e2d1db63b687798fce1fa469c476d9af21fbc69e47639a72122c69d40239ab6358c6998023186105ae22e8226801f00ec6818203001e05aa231c04b0131052e2fd86cd02963262208c8bf013103fe45d880100ba118c07f84108ebf0a2ca3345338d2a14ca3acc74f08b228523a7c72b0fe51c963e683cd0f8e0f2c7329351072907a60f493628e471404ae24719ac32182c38389648e1f019c5e24135927252dc09a470b8fee490a24dc49b1ee902ee05d85aa8e0b019c00389d88c97018417b447b88364eaa1bac47906ea11ea320c17d04da111c9d945ed844a117a2eec067099a131c8fe83df27790c6e3e487c105420c6a295c6f50c8114563f490f0898b031417b40d18fda0f0c39e93ed0e8500f69228859103e214445d803d0cc6029c21792b501a2157ca9b44c18d32145405c84c1013a177433b87630d2a19e41b585950989145637180b9098202741ef85dd0d121a5422b86e10db6182400392b12e0e29cc28a91eb199a17b493844c188ba4ac415b862d0172115c37197050bba19dc3e486e10db613048c1864b0a561c1229ecb9b172614f45cb4705aac61892325ce370c95189629b82d30a7514ae3e480b90dc6161c22297210b4222243cf44c18d121f2434a85dd0dc21b6c3be856d0a5613042be8728898315f46669271068215e42c285370982189233bc6e10c120fe432b464b90322dda2eec6e30dc208fc3428e85001209341e783d1242a27d464286770c9500a62ef85dd0b1a00a2027c6130a02013a37fc2031829119e37a8141227e24a47d0816f0e4a1f74233446ba93e51f4a53940d08d6517a37ec99523e91bce03686d7808e02620e5c06d013107060e5806703811b1651f8a1a8cff17fc33f46c392564932343d141000919be02394df033e243c206466b8ece0e6495e46458c1613f42f288e28c8731b40558c708c23000c43645e58f361e4425886c28baf1fa43ac45d582e6277a2e2c03d006e3c222d5d39306ea094a24dc49b09c21b5a24dcfe309ae3dba242c2bd093a4a7cb87444d8a6e4f4c0bb92c087db4dfcb0943899f922cdc800428f893644ca12bc1bf025107960f09286831b23045c4418584421c8a0bcc1ad0035049e6bb95251a75042e00d8130806300c40ae83cb00ce0d0408581790442049c0c681e5036e317462c8185176906de05c828f0e0a0ab2085c34123a202e4085817b82f61fac651417b993a1f9464f410b80620d04001810b02f625fc395825706821cac0858031000605ec4bf83650712057403381b7175230040c98184836f0d04395810b0062000c0bd897f036e07740ae918d22fe120c0629148836f0d040188003021605ec4bf872b02ba095c0db838987da317212bc3ed18b106de13d83cb000625fc120818d00ce2edc0c2c54904ca095c0db410b82ba0d9403380f104f60f2c018818b0292042c0c2428f80ce006c8cc41e58ff6471a0c2c06701722edc6458c65190232240c9848503c900c6018804d055a02e432c804d009209ec62892b306ca1132018c015017201440188049009a46049d181850796510413d94b71bb60d041b28339276e0e24226828f0b4f40c44f2459b80ce006a2a0c60b0b4d0ede1db87f48a671fc43d4845302e5149e00e80150133006c03380988a471c7cada921280eb0c2c03a44f9806e4ed2262c39d182a336438c8cbc886b161c66643ef9a9612245c843df802e007c04c43a586d60272070c1ad01c10e4620a853086e7414c79582bf1f91092e122824a869b1054339431b86be0ac218bcf4f1e120afc7b142eda8ca173c79c42db8cf615d2147d2b300ce02e45da8c5d189a312c62f8bff1892316c62987e50e7a1d9c0ef81930d8909d63e096e684470b7c16d867528ad07ce33a82de826b05e40c2812682671174b45412b8c2200c2092ccd32406)) (q (ReplayFast.packedGroup 6 0x11c468821507060c442c8400580124acc00d81d92d2209dc056837709c6019c04a872b035a299401d80051fb20c3c10a833727c20b9e10186870f7908561a3905305ce08548df430f800a3f6453292b300360764b488277015a0ddc27181ad061e428c1a583ce800b09dc532803b2566006c0ec9691015a0ddc27181ad0eaa17dc002830f06960ea47e493fb027e48821a5d2b3132a299413b801b03a61cac19b87d90e264f8420986fe800b002405683770bee09dc532803b2566006c0d681d92d221d5445884e300ce025439583d1066e4f841a58203000a20b489f88f710ae152c3de851113423f521e8c34705ce54b41b791bf1f920aec80043cf90e2414a1d4c2bb08d10dde7ee846f21490d2e532827727c2080c05692b30036076439581ad06b2124c7cb8682861f09dc532803b015a4acc00d81d92d2206b42fa834b061e42944aa9096861f0aec80a830f20190d2e7ec8fdd1faa0c3e3aa88b082d3111c7e840ad84ee02b4020830e815b00240b480ad06864f84959801b04ee074c3958fd906ee0d2c1d48a6501a61bfa1e6c04b0edd0d2e95980ad02d23f641bb834306960bdc1d4c0092566011c00d81d92d22074c03391bd081a02647e783a91f9a110c8b4844f1fa218847ea9021123e25121d4c2772566006c0ec81ad2c7a3f5427885b286974acc0568fd906864f8413b801b03a61cac77f8a650696080c34c81f686ef191c4ca866c861f0c3c1f8845704390c3e959915b10b222dc40382772566006c0ec969106b21384998416986864f8413b8fbd202201042fd915b10b220c40b4813f067640020b4c2771f7a0104959801b03b25a4439581ad02de05a4270837708b24012056c00906764dfc959801b00ce001c1e786b9061e24941e885f32566006c0ec969104ee0d6427083f10f8606b41d480ad0b660f321d4d2b30036076403390212bfa0ea21e8c80725650f3e95988bf06320d0c9f084632566006c0ec969104ee0d6427083f1035a32e43418139040619540238a64879b58f44178cb884ef4acc39582771f250f2e4328f5c871710c4240437589fa1df21b4d3ab01820dd21a7c6b7275620720a5c14b263e239a154c5ff10de21fa0f1caa9092104eea9d885080c700243d440238b0e16346b180230b0e018c30c8ccc80c715e42c38d5b0b0e3334241858706d6018c09d802305a61544363806703c64404351834f174a2e2c12e82a8869f078c12d8d331ac20aa63ee87650736450c97c88a91142228c44f8917127648c49ed873b0e72210c58b881a849b1adc3e397208277163c2c38c308047019c241858702765be40118d5f049a0fba09dc58f0b0e30c42c685871ac6161c09d91431a6504ee011858702765b720edc5871abd04ee451893b1152227c450848300ce078c0f08765256e4f6c211847d0d1a1f7409d8b231a8236141e1839b108611949c889170e72206a09dc06707dd008e01182a880c70f0c1e48cf0804716342c785871ac633d46188d6115c2357c07c86a704b61f7424485791ab607843b2834f1a66008c30a92ab0ac24bd447688a91142032409d889f234e4adc37d806303b50d3e2418d610fba5be46ac845506d23432154c58700ce2e42128c6b70fee44cc8ca91052e0e1114958838a849b106cacf42478dea13740a0949a847f423c30e9078843b18042fd90a283cf031c3ff41db87d2029ca8540a18f362da439040098012385405082bb0fe63a22050c1e71d260d0c0f38e9328fe076ca028e851c2a08740508e890bf61c946fb833b1cc204fc73282470a8e4c4411f424783ce3a4ca3f8e150e4a37dc19d8e6101423a242fd813f29de1c9c11fc4591bb9076e70a80a11d1217ec00483cf079636f41b681ad107102860f38e930e4a37dca3f824d047e0aa47428343148a36f40ed81b508b21c94123823f03ce3a4ca3f942d1bee0cec730813f1c2a00246ee82510e4e02844dd834e8553079c749947f28e61c8c00a834304a33774392947f079a08fc12383d1285a51bc3c0421d8e4a37dc0f38e9328fe0f3411f8247079609441a18e65285a306c10e873127f236f415494730e461d62154c24d079a08fc1e58e850bde06d45d942518e4a37dc70a804100123cfc74441e79c2a1c946fb804128fe00240f38e890c3e094474094251cc21bdc22b87cc84a3002470a81e71d120aec3928df700820a6442888e107d63a14302947f0dea050426e84b5281614440d684fb0ab1079e1f58e150e4a37dc3028041001218ec3f988d510a2215c42e88e11252079c73094251d021bd40a084dd11f614ac25a940b0fba119c37882a883cf38543928df70fe6235442b892910b220c442888e1026e217400483eb1d0a372c6de805b0c7618140208dad027e1bdc9d2874f1d02137447d8251096e501c8a5852b28161f740f3846704b21fd407e94c68e9f00241f58e851b9636f402d8e150e4a37dc3f988d510a251fc306860500820f341e884e92b8a444c6ee801311be50247398e6f28b20f9c5f48e5287d738543928df70c0a0f3c1e584e30e9e3a243f988d507d63a04a128e61027e502c0d6836c8fe751fc52287f28e9f38543928df70c0a010400482bb0532215c1f589291d022394a128e608e4b1d3c39247cd9d1a28c421f8e728e4b51fc1e783cb06da0d041a2817d0e4908d639e82348f0b1c0c17b4781982a) (q (ReplayFast.packedGroup 6 0x4b4a23870886eb1e8c1ba86e10db6103212cc60b0dca08ae12c8656825b08ac2d1859f025a12542bc8d4e825b5afc2ce82070a360ff46fe8ddf186e080c75287a51af6168c6a8822b08763ab422884972d4a3af46bb88cb0cfa387442d812c8a57168c2cf84951a9d146e225822b9bbe08ac38d45198b3e167461b8579186908ae21f84570da208ac38043fd9cd64d3410342318bf20ff2103c71d040e114c6ef4207840e1c72115c22b0e11081e74a851b040e08c42fe8519087639d2118c44b1cd508ae2d18230840f081c28d8e950456112c295843b1d5914ae2d18e1d046352a4a5f88ca845717f426f843b1db1081e103851b08763a542fe85a3223639d2103ce950a36112c21d85b90b3a334c2dc87870bfa081c1d78ea52da23aa2103c7871cd6139410394471c45081e2d182310456167405394a91196208498a8207107a228c8a18d388a373a3c22b851b08a21c6a28dd6ad1d2a180cb6896b48a335a9446191ee8a2f59ec958800311c6182c2b984488a270eec30844f1a58211fa25bd5232aee132225ac0412992456a259c2672a2912c6023821105c1003e31d800e87530d641d444758fd211d43eb44938c561682237c601290911a666e963f1981119e60a825d04b62dfa113ce55006e505a004c009044d11960048924826b002409a41858012061222ac0090c5d112600485e488570024322441b801219da069c00901a51036004872886c700241b143e180120f821fcc0090da90fde004874a841b002410643f18012145a1f7c00912f5086e004821a84fb002413e43eb801222120a8c00902a101ae004806a841f0024107438f80120e3a03bc00900ed0f4600489b4879f00244b543a9801226e21bbc00913dd0d66004867a8697002428c406580120192188c0090b010c3e004854c8167002405942e9801212c2172c00908550b86004840c84ef0024891425980120fe212ac0090621094e0048254829300240a442418012094a10ac00904810826245931883ef00243f8877507f1043603786d681c74ac44714031829a322c104803116ee2784134810d18de038cb43410d821a05340188b7704d227841048c8f0c6216d4646814d120a1d9c5bb826913c2322c2ce81f70a261b249f7873d06ca31920fbc71f0429043601889e116ee08246468c8b191e0534318859d03ee44f448289071276038c63783c50ece0e649f4878b0ea21d6a071cc511456289c98183a3032e3182018c209191a322c647814d0c621674033968d176e00c40fb86d91212241441a89470d96318435380e307420d94632888f0e7a445c28f810c81c7323c63782e10ea24fba018c067041231441da80e3006108260a68c770412019cb469524842b1654641420993c25ae2018c01b006224e20ffc50125f5024e60a8aab0125046e35f8c76821b0964aac40d5802a009406a410580121fe435c91312dde04342d541038812146a066c6972c950296a238f2e813f029479d809f0199029622b884c813f027c79a8f3b020a357c08180a51ab9041604f86eb2b8a2132081c48b02062e42066c09f02622e4433c8f35199a0bdc1788393058a02946ae80cd11b2122c6b18d5f0d6e253c69992a3114222441dd83a718624bfc69140a5813e3cd40118be50cf22b842c685790b1e358c6ad8c310eca029478481311722046c0638105087e3ccc6c48f1c820b3c240f082591b7e36ec79791af08be108c4a489011092063c0c88876814b163c61885791ab6078404f8f3500462f9412c858d1ac619e406284590ac23cbc8d78d3307ee47442e188af11720e4c1a0834311c220cc1048f131e7a20ec02188f9048e4f6a04fc09f014a11440ff8f3b020a112c229843b0b323cbc7848f330abe1944053866327150416052809f1ac6120c25184951722352c12d9219221e333445391431b8e34ca04fc09f08a63c2204fc4511e761dfc225843b1e5e027c799410381ce3332066cd5d172223642458d5f015b1a543f89132814b1144618858f1e7630c42418d5d0896114c21d85971e5e46bc7848f331ac60fdc05388af019a22ec13494a925364c2a04fc03f22b100160078fd904ee4acc00d81d92d2200143ce8358800b003c002904120224acc025876f013e112c810409fa0fa19a404ac43f2109003e05292b3003606b413b809514ca027c1ac83f100760ff445c882110661cac00786dd015a0d0c19b8102815b4acc00d81d92d221d541a18376814b115c2258095000a0bc405290210dd6041204fc2772566006c0ec969109a2138c270837727fa0d6204ac2772566006c0ec9691012a138422c8358812b025400292b3008e006c03391bd08b20fc41ac827700860ff445c885b013e520c7de8fcf08923f4433484512041025600492b30036074c0238067081a0254361800505de08449cd409f9ff20aec7e34095a566006c13b81ad08b20d641f88cb9027e4b9419b8fc8800b0024959801b00ce001404a809f042a1b7204fc0ad06ee02542fb92b300360764b488755000a011c13b84e300ce06b4172835923f21a0c3c381ff014a0ba404f42e588b2001210ac2e50cdd025600482771fb20104056837725660014023801b03b25a442718067012a070c0e9872b035a0854851830f13164f82187c2771fb20104959801b03b25a44056837709c60a6c42b88551252248c25942158012) (ReplayFast.packedGroup 6 0x10fc8059091050e420206bc69d1e6a423c7e980cb1caa21641f2801703fe0c32057c14100423e348478fd30bf60a1434e8a711e6a41e402e83e7006a032c2558e791caa035c113885110b2214c1308161035e200440b88030ffe11ac07a80af014e15320a0cfd3028201442074141868a424c0e880cb029e008426883390316413437b81410a421614a6d41418d3a3cd48478fd31caa214c4018859102e214440085fb006e0a1453880cb095639e483c823f01ae0f9ca4f94a728fa244c23587510ea61aa433186670b0100860a0869d14e200847c6814102de014406584ed029e0d140e883412126062c82e8597192e1e1c99e416f8d3a0c920a0c0211f1a44547d340218d3a3cd40b7802101963e9c0d684e92b8a04c452a40218d3a3cd40b781b3035e032c2558e79211e3f4c0a08233227e41e411f8e5501ae093c4288801281a529c5d580fb11e223d4887852b00420482119c0cb0a421a740b781ad064a13a42ac416f8d3a3cd47e98233212605bc006908e82df0a2c065869d1e6a00d40a0913f02de04fc82681390a6a0f84265829117720dac2a88a4685231c4c148919b0c5a0d5c19b85f1066a21e416c870c87c3139c065428b8466424c7e9869d1e6a0034847860d1b3e41b2119c141227e1a7479a803502de04fc19d904c83ab11647af4141916a215c065869d1e6a3f4c0a0909309d61c1c0ea86131caa423ca3986590e6a005c94c81f72dad0756998906c82833f4c45a88570d3a3cd401a88d514e2466c4668e7120d9032e06581412126141428081d48283032c34e81411fa608cc2818f8d11aa29c4466919a8467032c27f81d587c23e320a0c0cb09f6216445b80cb09a21a7479a906d007239c2065d08b0d3a3cd406590931fa600dc0a08f8d03aa214442c88e11062091a0eac1411f1a3f4c06590930d3a2354538919b119a0f820a0c69d1e6a3f4c0a0908f1caa050484780cb2126422c34e8f3510b222dc0ea895720d90756065909303a2115c1a0909120ba1e1c22b84590aba0bdc2c68cd88283032c8459093222a41b426c8fa681970754845869d1e6a0d147c684db028241b420884590676423c7af840d209a3f4c5388e55051627ac4288859103e032c11941d58d3a07548cd820714e107560ea8f8d269a0c4a208d2990c5618a4529858d2d2d075684581d520da10448478019a8e64a64b3d80190bbe189c215441183aa41b47e985fb1286116420641cf839e006a206cf5f04060d0c82e43e1a0da422c26d8fa6861b423c45b906d1d223cd20f3c0450619058e02180412999022e0209477011500ee01d816303cd055e0ab958a878b04bc22c860d078a0f8432c836b08ae195c93a862912e210449b984fb09de10342c388048823183432b8627241a49d4522844b087e1bb416787f711122ab48cd89c087c3196422c83df8d320bda1e2c459078a0bdc1ef869907890f7e1e284590c950f1622b812f08b219643638a4528ca3cf479d8f1d1e5a3c242bb92448697110c227860d24ea0b3a18ccc8514750b3e3cc847884df217409b9121273102ee35c84c10036073452288bf035a0dac05d826f0632260c02382f1058a0b3c19b836706860f1405a8f9706964b947a78fdb1fba3db40518fc8869741d47c3904b1f9a21c47ae431981720f7a137c0bb0d7213042088259808e0bda05dc01b0982184426180bb0c2e0b4c9d584c307fa168484640bb932a4ac4b3d86b9117e23fc29386e50c22006c1b581d3148a073405c80072bfe288c18c91c104b2588412083e1048a02ec9d9826f069613440fd899e8c23006c1b586110c2b1284b5e461180361ae450884c10c2e14c4a368367063d180e7ee92e520ed150e7de8fd50d7a3f3a1bdc1df046e225c1bd43c5878e0f0c1e28d048a475194796449186ee07c41fc429fabaa219c14f43ab8d6200120a5c2bf02950396072893884b3470437184912cf61ddc1d5825913bd0ba646685231011096617482590c5a1ddcb104523917e118a1b0c5430a4500060d5854f09fe0a0402983610faa000216ec2dd0ba910a60be842885bb1a3c16e920d256225822fcc7871fb500fe01f8039008a3c1a082c105238117de272907287d3006c79b437f80ce001c339862b0bc100362fb82bf00190a1e33183e90bee187c143891310a20dfa2facc7d2c4513c6036800489671fa425942f385e60db43fc86e8804f009c27845f38172001c24b83f28a13142446945ef806e59fa239c4970d6e10c423985212e4117961a0905c8b6b2f1466b8caf262e334a2d9c4ff0b572804ace45a3892e5b6a119c43f210106c624582690fce020c2a486b3277e4cbc3dd8233045a06c2159ca3916d50a8615082b28b3f37547ed42018172001c4b2412d825a08022cec12d1b1d028e09680a281a304b40684581825a196a2b9c12d26d91536096884a846f04b411b454b825a203a295c12d1091146e28d8a191f99146e02280411f0d14661b382b0881b240c7c8435986b20ad204fca55013d0ff6319888884ff236413f42e98c160ba42f8412d825a1c721f2c4eb07c9081e305920c825b114c0968579025a14ac1fe412d8b3e16746b796bf0a3215f42ce8d5d0b060ff4228843b1bbe081c38b87b50f5e16746bd812d0406059c3c58beb12ba22ac8a1836b1a7104b6206812d1bbe380c70485ff2da110361a2820687fb))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4003863b1b5e01d418684c108361ab41c29131051a0d1a03ac0c5017201d49bf913101e608f4992816909062e0466b84b3197905a605c80210c2e05cc3a0888880eb02e403a8daf02d25314103c207068d05a605c801305560404498932706d904b60aa833b028e1b1c305830d0c72146c25e81691f9a3e1c8258ff320ea3cbc53090050c0228342d28a1f107232343ee878310a2197c0da812d04dd05a6a238fdb0cfe198c0b441558fe2182c0aa41478c16051c3f881558f2208aa0a3c33b0c160c341a183450c720c8437286df07de13440a38fcd1f0e3d741e58ff326f241d20a3c30d25ca3db47e58fdb1faa3f247a785ff028e080c0aa4321a56205cc30b860b06860bdc10088e30482134427e87f70f720c4e2499298861b115c30787a30e06111422e830d25da543caed834306760d1483990851ec6410431c906320a645cc7ec837115710c361ba8457094d02f633a80bc8603180487b42ed8c524852173c76707590b8e9be93be85b70f8c94242a187d60a8216cd143282648c2158d0a50bee3e4a0bfc0670bbe1c4c3a489dd05620d641a3801f0ade283c264927b24f205fc0b741c994c20e242f5874d105246920dfc067039206fc3e5429f81060a7a165d17125750aee2c884ae843f0bbc10f82f085730ff4b5d4291994e32b41cb8ca8808b00e40228f1c814b1964225869d0a6a0a44241829b014a3c7214dc0b928ca0dac199429189421962146c1d1134e16ca11fc2db047d06c632481b08517153c1bf42878d6e17ca004c243001107de2f181f6850b01142f7427d80e60e92015c02b097d09ee00d82ec849f14d422642498bd2503a0fdc39303f508fe180827c846714d431242278c1611220fbc5d31405012e025842483ab10c414141b780e60ebc0d9c09d0cb20bb20d7d14307364d042b4418b850600120bcc6050c0243b20a4c281029105be2548d53004105861a082f680a3014402683410f0904ee4f0933b10c100fe30186cf007e3f6c9729074807f00fc972894120d604ec7ae403f9e9e3f447e68a3f07fd00ce01f8f0b1e3e00cc7a841418866120209fcd7b2a4a34fa09bc73714be18ec23a412f916e471207ad2bb1e821b9a06bc267014d032e66c8cd30ac632f2057c6030d9e267c3c38fdb1b3e41d2053c7e31c5e2c7a045c7c32c4901ce03980e7036d01ce033807304f602e41b286cb003619642e78c511fb23ce495982b906ee4d4c043c4830b6901ce8e887fb0b3604bc62892b306ca1b2c9db83a10af20fe202ec84f17ae11fa010c0af1fa6017484780a7212616ec30980731f1a00848468e79209a04fc043900b051a032c79a8a71011606d472a89eb09ae089c4288859211641e48938137102e11643838637109e202c4e2808d1ebe17c417c83490016016402b825b04061974165832106461dac1bd40cb814e424c2dd8613209a101c0398f8d1fa604fc2dd80a72126008484684d109ea422c04583cd003641e40d6840b2982510a045cfd300ba423c0398f8d0042423479a8a710bb1021e04380731f1a0174847804105760a6442c881700424234045869f1e69022e053909327fa16ea043c0a72126141c2dd405d8b76029c84980731f1a00848468a451fa63cd43af8285036a49d483c83e700ba022c3d3833b09824134848813f0c02456c25a808710a21ffc06381d4811716ec5228f3524ea41e402e8021211a01cc7c681b51fa6466c04540af814e0cec84940a7814e01cc38b8476814f3f4c30280731f1a010438b8021211a029c826833720ba02bc79a8a45132a006c84781ad03a61d5417188b1204a268484540af80e63e347e98021211a138c0da845905ce3d7a053cfd300e63e3409f80a7227e215c4a040a780e63e347e98021211a138c881944302f23cd2039c0cb08ae01cc05780a71fa6423c2fd8021211a035c849875501ea41349fd893f10b6366a07ac021211a01cc84780d721261d5484880af014e3f4c19e905d0f0e17242d240d7a69a032e03980af014e0c4a057c72b14e1029e01080a7068a5612053c021211a029c84584d5015d029e0538f35039a01442688073211e0084846834517f2424c1a085970eaa417422b8bfb212258b467640a780e6423c7e98021211a4d34849875508ae42441a0824f20ba17340658787065501ce010908d014e422c06b84d109a601ca06bc5e51fa60d1484980a721161bd43958f350042032c4b4877d2121032e7e98605006e24fc42d915a815f4d3484940a7868a029c01084c108ae1824010958520da3f4c39590cf23364baa053c34521263f4c010908d2122029c83680450e563cd44f188b910b60a6a053c4f311a501ce469906c8077139c29094db0ade457c2ef8525281201cc1e783f680431a7479a80cb0042134405780d720f201741f380f50282424c0b091152b8a3e3422b8f5f049210fc7e9909112824204142881310a22164053803b28610586010906d0196134405780f50282424c2728f8d0d3a3cd401c92b10cb247f49e586c70ada420420d90910cc619fa0a0d29901c65b5c0fb865881eb032c07a802109a202bc06b80170056053c3888f8d2cf6504483684e521261c6421540f58196008426880af2562131c2bc855481af1484a04801f256247aa057c02109a2032c84781411f1a02bc29084cb209a3f4c06b909309ca1bdc836850b08ae) (ReplayFast.packedGroup 6 0x130443084570b0a09fc3e2969909921622032c45101121a64b82813b10c61a44344826d00ce001c09c82b700ca046403b86b7258205ac290838f06860cdc13a413b8d221a240f78a0506fa07e209cc5df0c6e5c142c780670042001443081f70112046496085950aa9046622296da822328b4628408988a21a540e882d3098205f40ae836b0672060c1a085990d323ad4b078a2d01110176157807100b903a668b8d811aea35ec5ce8d011ada03a461e40f38d5e0b3a06bc4570e0603cc2c98451088a01cc08c85c30222062c06b411186d6044208cc4c10b4d04462e183650efa035c0b782f3000903ce079807304fa0dac04f40f388a2170c268807304fa0dac3be91b52d32035e09d802081ab064c2b940cb89420082044cc8f18de301c0448c76817f34f41cd8c3a817b151c2c38d62813b02745ce80731af6152409f409d9af615246478083035a046404e8f36816735ec057c5492a49023e1b580bb015e34fc6b68d81187a14e40f08cd9016635fc1aa88a511de023c1b38d168167360469f83c300ce2e7413386191a0250d407c88a10a960d9c0cc8d16815f02ec03384d1015e581c534839b0c9e2e4c6b5871f01ad02be0578c29187630cc38f8367183e023c47582a6815f019c05792890166240469e8b9b11561f8c1cd952e81771544a6987c12bf902ce94488fd11de023c47c89530e3e210c1b38d08815f34d46b5825d07361c7c05340939b36520c9f38fa481170bbc015405f909e0d3a028c2f70116253a00fc02b003e1b8c963401f810e00ac00f847b26fe49e418f87d105a201448ba80b9000e0744399855c80a3007c9bf809300560bdc8b8930708f60c7c14181150c2e03cc35c8a11017214bc07780bf06ce0f4200fc02b0126185c04386b914220be405c80072c2602bc05d8531003e03548988111049e206443090eb1fda3d0c81790d521d217f401b90270f11007e049802b22e24c1c0798087017248349c382ef0616014400f95ff068e3f941b3814880a302bcb09920d012600ac17b9171260e4e1c30b86b9142214c4079808700be0d1c1108051057a0714830836d030608ca057d6130056024c8b893070c2e03cc04386b9142202bc906938701660d1c02881c50c4502ce00f852906ce57fa057c69d2c2600ac0499171260e185c07980870d72284402f80b92262044405782f701da260c09c8529035a07441e28347016a0564b4b84d1017a466c1ca80b2817b0af44308f8519722982059cf851fbe466c0bc940a815f03bc49b40938d3200aa043c02b0d32017c19d860b0d722844015920d058e44c41a28245047a044417b93250dae202425d815b01da248202fc02b0d2e0bdc0aa8532805702e436380010982017c015877f0fe244d444480871fae427c14d85c71e6e249c522885b290641c2043c593155900ae02f80750002130460a80b9010e3f2c8308093015e008430b8889100a16841898aad00561f4493a9067050e415c6cf81811f0902be05c809306d6120c06540938036148a043c0b9073a0daca328a8f07d1017e00080b90fee161c25082d30fa65194ad18f3680031a7402f80870172519479d967b014a01d400086c7012644542d980b9000e1e3469682511411024e7968f1d1e261bfc0208f090cca381c794405f810e01d4000863b061a0bb4129805f03e615c43c6834680bf1174b8280a50d5a021c34e807501723054a328f2d1e12080c789911500bd021e05280870d2a16c2043c07506d602e42338c15038e00040eb967b00c6074434e85350c760d9c43c80870a9e0e741bc8c8d06f221ac62740878c76038c1e286a1064e11a4658407580ea14d499380b90c76021c1b38caf1702335c28a8cbc810f01d405280210b1e02e4444869d264e00042ae836d0ab651940c381ab0fa23c7478992bb0b520f1479e8d9f1e5d01d603a801b0172519479b8a8f0b16568a03ac0b9000e01d44ec825680eb0d9c214826d00ea02cc00085d1148a165c0be84c1264e12f4043833b044628f4148945101c61344544832e810f165c7cb8595015e337a03aca4502fa09b431d81472562104a000c63b0d72284400080bb00ea05a43728189010e4c9c49b9131119a051c049842906d9024e49b835f048202f410a826d041a5902043c1690dca1ae404996ef06ca0a748e8836b010d024e03a80010176130417c80931e5a41947e58f5b03c60d240fd83792006239c02d885f054907ee46684bc83c7000435c82e90979024e0c480750002130405d86b90c76024c40495ff05d200740a381e30739024e0c481690dca1ae40fd809306b6090433a83852c41024e0fd9131048a01d400084c10d72284431d8a0b17fa1f2435d838d028e277c04941fb8d7206240b486e506be0d5c12080bd03f5062603a86b9062a44a440a88cd048a08f41ab9325126e07ec25e416983120004260816883131ae400084c10dda1fc40b986170e8201d49d5937f26f649d48d5807921fa0b5c44c8189040d01d62298001098259ec0b4807524f1000635c80a52cf603cc0008075062a49e4356816881e71ae43fc87970d5a5bba000c0a5000249d49d5845702d10006052863b028e0b74052869d0d7202e400380f30c565c141f691ab2e0e5a144058079083e1b0434d81730fee4dec23990fd00021662079c02101724eac4448b81197a163c5528a3480eb)) (q (ReplayFast.packedGroup 6 0x228c486893b021230e41648d77030e16346bf8a6d0e3e05c40538d271ae2390c66a410980ce2e641339435115224340088d5f0b1e35dc37c85971afd00462c98d7f0022019c5f681091a7616540d5410980e600462c38d77173209a42c98d7f0afa35c42ca8c39002234ec0848a6d05b2031c97a80a7253e198c2fe848722ba4464216401199aa161c2c98d7f173200442ca8c390042354c2be8d71028a33f41e480f90afa35c461c81e10b0e35dc2c98d7f0fc20d94689836b17da064c0909144828b4c0c23e92791a4e108c162839903d104862c3951c8023161c6bb8b9904d215f46b885931afe1d943f08aed15e2120c254930b0b2a1184482890b122230e48d388f9221e22ac0f089d3119e4f6c8a18cd51a4e203469d930319fa0f2407c83030a560484091830700b6051406380c90d5600420d7cdc719a906ae61c81ab036635c40f081af03b506ce2bc81ab84c61f8c3bf83d314da0f6c454890d187235dc2108d7c81ab0f1c06a41a780c226f20d2c2b12d39068e3a0801e833701848b8419980c21fdc8b8418b948a273a0c4c0610dd9061e0338b9919fa03e432c825b1afa0dac69d94352c12001445288a911420a7418d884f128e227c8d394d3061235a43db87b30a72194c0f283d9037615ec6bf41718ece05c20c0c5b9004105fe9bf816e82f30184abc416b80c21baa0b4cb97171e08a45c1416384b6099c614415b96d62e245ce82d917290566302830082af018449e4149889600820a3c1a518fa598209cc0e5004104ce17a944c81cb0394251848300ce04cc03983330b261eaa099c45301ca0184b2540e582721eb41c9813309064a7c09c83af074e346c09c83af1a7e039403384a302720ebc5d88133090619ac614413380e654fc072814700ce128c5d88483017204cc0a6827082671a942518132827301cc09c4147817254e209cccd9197a039460a84a30906450c454890d227a334a09ac3430be90396072849902720ec425182b881cb04d42cd80e4814b00140528818826b166c1108341026904ee6bb8545024d04e62cd8512826712646a8407facf649d403f412da6fe52c2095c587282104a6300915a823307042d940e98ec20d344c996c881c30a148ad40d980c20bdc01540878e7a0462001c65901c2036403083430676055430586570a2e15f4af881292cf618ac001806700320d1431c920d025a04ac03e858705160d9c1b5863b1392021c074849e81c30d0c19d85170252000c1a284d101c103a63b68ce101d25a9c05f960110562112096d1d7258224cc0338007087a25640ad412b868604aa08cc5d7110e50d203ac06106ca1e5c43c40038686000c0158658800759ec1a1860b0cae01d431380030b0e294a001c003044d01d603a811900c20d0c697816e8253141c28b407582520db4305920d0b52090c03a80b90502046419d86570c520d0c030808705ee57c407683628253182c32b86270686018432c92c7129d046619d860b241a0d0c030865902324dfc17b812908a60142094c34300c20464af8860b241a0bdc1a583450036000c2d4893314b5046632c80d9868600aa03ac60b06860d14001920d023255c41b685a9034e068c09480d900e904ae2ca85168233165c2ca854082230184b16400b8016033a085c26704ba2dba082c1631edd006600c869d0c1618ec32c920d068a0d0c09640f384961d1a054c3cf02ea07f2045c061011501961308064812f09a4054408980ba0012040c06105e1019607c809680c73e5c46c406181121634030810500c6169c044806508a200842c3802308ae020434e855103a20b6c07941058112018c2c3932a81af28b43b840658266018403181b280c30184031c06308ae1a6403280d680c7018c1b586ad06ca0bca031c08909421a642bc858f0d2a1fdc09986790fa60e7403180a1197a336497a8cd081e70efc6284089811211440104089888a0222061c8471a210226061808902662222061c4830186022414180d7800a3142061c0890cb204cc003970509821ab420d802b0d3a0bb4031855b0aba3f0c082838100ca116c22080c32afd0226095848302661c0c34c84411aa6278414180f3000902062418065010202244f08d53000a111414140898906117408540818e061634976806518a2001437e858f0e06035c2c6839d0f8a5a645168343068231f421a40658cb21a64260869d00ca1b84304822b017218ec186802b0f2a519466b8cd9109a1c7c79e407b84f215449de407799022ddc2448c8a80cb1a64031405d863e0172031c69508a211141b5806301020914b6d82b880c7019c03287f70196120c22e80892bfa115c0298551038e09e41b5800700ee1c2c8ca88632b561bbc17283110d6a0e74088806313e226ac122851900f50206044807718a204641b58065073a019c0d68005145a0f041a1833706ce11441b785cb06e6202c53888632b5627c42138369061e4e7cb4c93890eaa14f429b8f391f26134404091be82331fdc13c84a1000a218c11f4077811218ec356830d00560cdc62881ad08ae0722032c0650d320224033800700ee09148eb81ed03d6115c4cd843d00ce09b40f881eb04861a44344858f000e0d9c2ca855500fe055cb6b817e80ef022403b816b07264b0429a836b0d32163c092407780ce0dac044826d08a200842c78277042a0c3c08c819b0b2a) (q (ReplayFast.packedGroup 6 0x21cc7e540bf832a018405f812119c221ec1b085eb25ca17e2108c0210d6e082e0d9820703e208541cd837883ef066c09d967b06da02dc075801f0116082ca2e419b82761fdc1698685047208ecb3d836d065204ec045819b28b907d62b0817683e7426c04f4135a0e204d43dc41eb948a0eaa02dc05900b64f0a0e1c3670751067e6e8955b031f1edc10b409f8036027a0bec061055905ce03087d8809b0184026415380c2253a092c0612269044e030828e81d7018430b40db80c21e5a05bc06102e5028e0308898812317f405140898cb207aa004c0612492163c000808902ca0dac1b386590b2e1ff4628800510160bac004864105f900261b3826d00120ddc24882450acd02261b380010cb2163c010816f01120712000c59500020e4c1b5858f07762ab4092404b86ce012c00181d9148a05f434992b11c7e49c42ca863b0002084c232807d06d6163c0fb8c83022a02da025c00106860d9c136821304aa118c0c7869303b20dac2c785950b0a02440258824812309b4000821304aa070c0ec80db1c7e0244b5040db8a5a47643e08edc81230004109846500c238fc04885df29aa5b0c24b85ec81a700ac0b5400180c20004b16859502fa09b408980010b1e0184916859706ce0dac07580db01a608aa075c595090607d206dc02102a6080c0f882070376083438f82e6800305f4136845301de036c07581f3033e00040b541138b2e0dac2c7826d046a0084119821101de03ac22387050436272c1fe811308fa0aea119c59702fa0dac030826d046508d62cb817d06d601841368453046748b4b1689ca84371c1410d422f821a493a115c08b0dd5025e8a4822f012d06560ca96a7186d08a63b1813283cf079c7c94219a2ea21e20e5c2590395064ea7e8909128e222c2a487e703260d4c11a851f1319061e21c911d02c9050624193ab2d5504e609c8187028105c61cd8170809b01341a080d8809b0744110804d023213fc2ae966d0fee371c10c863e844f2fc4111cc8f010604c210cca490595079e10c8020820b079c142810481e73e5c97580f2831b167c83a40f39e5e401431a8838800f001c079402d805a0632064c02d0191009e016802682b700b40ad4215805a0aca03fc00700fd0836016888282d300b40b44207805a208a0bfc02d02fd042e016810a822f00b408b40c3805a030a03bc02d00ed0466016811882df00b40b74203805a4e7a0fdc02d067d027e016809e83f300b425b41f7805a09fa0f9c02d0961028601680a083e300b441f41ef805a1f3a0f6c007154107ae016827a83d300b425241e5805a097a0f1c0070bc1076e00383f2839300b452b410f800e043a0e2c02d13c107060168a00837f00b44d441bb805a23620d9c02d10c104060168100835f001c1a841ab805a26420cfc00713cd06560168330832300b4a32418f805a0b820c3c0071325060e016956a82ef00b47204165805a12a2017c007005d05560168b70828700b45b9413f805a2d9a09cc0070be104de0168b90826700b45c44131805a2e72093c02d16ed039e0168b9481cb00b45c140b9805a2e4a039c02d16f5019e0168b6a800f001c016c0b90022166c072806700e6039c093858f005a34fc5f88c3d06aa22a442085870af2358c6ba81e123465992016c131005a04cc60a4131805a04c403395a2826700b409880730e1e2a1465e402d8b3600b407341318b0e039a093c58d01cf03942cd8131024e01cc0738cbc824f049ca9280e700ce2a3a093c0e719a5040e00280e982d6120c51d40cb8cc622bc45988bb124610bc896855f2a69019603085d480c7018c05c800708a6050a031c45302d602e42cb858308b21634500859302aa018c2aa855d02324ac41b584cd21360192031c0b90b2e040436b845902aa1fc422980210b1a164c03185ab01933e5c04f4063817201840df913500c5031e24180210942031c09c836518ee2e2469c812706ce2f6404180c91a7902766c0809d17e10326a7e890b221e0b8a063c13907a6259c06483670142032c6448b9717d6020c063910f114e1db41ee40c986ce259c0108139019632245cb8beb0106125c6a880fb21f2165c6bd40c7a432008424b8d50804f009c5ce40b380c244ca032c5350a9e1a2a013c26707ba22a448680270b0a30f46c085791af60b242be8d62804f099c1e983dd1152227c4868d810d8e176c05c8d7500ca35ec059813f12ce1cfc29a85e70906208c6b187d10b2a30f406481830d6e009c03092c101d2168c20080c68193018405c819f07721b5c0bb845f018f108c0b284ab23b2143c38b813680cb163c61e81e1094200843fb85ad04ce0f7445091a71152209c45288ef1b020f0c03091711a0203e411b806500460b4c29a85511ada12b4081808e80cb336457c8af7191e01843638bf100ca064c0c781950322031406480c71a2e35b43ff88d7091a49dc991829d058a04ca0b8c71f0e7614e4a48414599e633ea09dc45302d502ce6c080b317e1049e13481630b1e34e2090d0750f0e41da084c061277500460908d7f0b1a04245f680111abe04ec00881090aba357c5f68d770a8a09f464586592d3104860848bed0022357c0908d770a8a09949098909024e20d40398365173235f46458d1301065bca090c10917da163c0d581af1a7504260088d5f00ce0dac5cc8d3b1afa322c13394351152) (ReplayFast.packedGroup 6 0x12c0ff8027256218341e2941108960cdc2748021000e06ca031c04b03fe14d4026805106da0004013800f000a4ac43069275078a50442258393066e13a4010800700e100be02f804b004e007c03080652cf61aec93a86292962168440c8c50803b017c0288027009a0db40008195035a012c00f801d050e00bc03380652cf64ac4001860d24ea25c41e294110402078c7828393066e1344034848303e206cc1018189103217ac39683890afa1fc48df84cf02ee081c10a806314ea150c6c492f480d30524025406780be0134028836d004e007c29a81c703ae11540408c5107fa0294010401d80a2009c00e85350206012c27d9410803b0134028836d033a007402f804b00ca1aec4b892c1031501960ab804a80bf0134028836d0096009c35881d908c62914037816b0212001424193890631014e01396bb00a31fe409280530096009c1fe81488097009c028805f06d609f40c88a8f0095017e028802700be008403280ad07f90196028805f01a601341b6800107820dbc00f83410c9a0cdc0b5800300c2117c01081ad004e0ff4051831f09a2030430186cf237e4154825903723a63d6202fc61500a30134029836d00020142029c01f02f901460288053003e0332029c027003e018404082f7058a0e9c2424051804e0144026801f00c2120c22f805300be10c42be856b0406081c0f88215018606ec1cd89ed05aa0d044df406382ee07c416c821480bf01342418061003e117c02f83a70102516418f94f280bf007c1ef4053877a0192028c01f034d0136063804d06ce26541b28027003e05ac07580d907263f0c9e9855b10325a22026c367132a0d94013801f00c20d5c1ae804d2cf6036431688cd00060e4c1a0805300a2213c30d968500f24d7c360869b092e0a0c0ea812503b601ac1628021035e108c2cc87db2d6e25dc268853503ba283c3c9815b109a127408e820503dd014600f804d01b20d0400188cd06ce009c4e38a5d086d0136063816a80973cbc78e8f37152a4b92023c535008e3212013c7f7024a1284025857902f24ac42c382d30aa2131c20c81d90b1a038c010802306d6163c00f8027009a014402f871f011e35ca02fcf47023a3daa025c1790c76012c2c7858d00be009c2c3806317de34f461d91ad1ac1018e3ee80631a662f640998c2918ee1c7c04181bc80c702843ae871f013d009e6c08d3f0fd2009a02fc1790c76163c250858d01b6018c1b2888100be2fc40988d571a020a7c68b40638b0e027a02fc1790942000c03a8dc700be1c7c66b405f803617aa028c0511a6e12b469a4051809a058c0478d731aca30d40b88d74809b04cc033813101ce193c05c404b894214d416985872cf214ec02585350b0e1284169853b2cf215e4b408a3706d9012e8a3836c808f4e24b46402b81ee048a00fc453003e006c01581d905a500ae015800302d500ae00f801b009607341b5869d005600840318207018a05ac52280c88057007c023809900d208ba00fc45308b2014409d801f009a59ec00180b701d600ac04581a328ba0d1c19685650706017c35b815306da0c3c076810e80bf04ec00f967b016e014407581a30116517402680030056159410c80610042018c077805f06da47442ae81b3040e134453092e503c9017e010836b03ae017c105405180a20d9c09d8003003e013402881d700be0dac00480b7072614d4010863b00c601c403d855508e6166203dc13b003e153c223824c80e306540f882032c7e030a02fc0eb016e00843fb802300f6161c3a081130af206240fc909a80a304ec00f92b1009a14d401080030c76018c02889b306da1fe41d883a1031202cc0e086a300be161c2bc84cd03e5017e061820d040e080c1e3873d0ece1f742ce4051803e014402f8071088e275452e4071827603ac05b804d000601843fb858f0e8203d408085650356163c3fb85790541017e03a813a80a303ac00f83651f8629ba00fc05f0d72014405f801f088e275200fc05f01b6007c09d80bf00420d3c14e813b0c7606cc0f8839300c6066c3f183d7114a21a41608003018a23340388009068203267cb81f480e30db44e3833706824284838905104923e4202fc0bf027601c403a805e80e302fc09d92bb0026007c00182d30256161c064405f803e02fc09d92bb0d0201c4107887900be0e4c14e80210c76018c0d9820703e206543f183d5108a22848d38169028a020c93b836717c501463fb8188803f01440cc801f0275014605f813b10f20d5c02f829d0042000c03180c500c200ac0288121040e355c0988d3f1a021fdc169827301f6058c17d8227023d048622c81e5097a511c09041e59fb63f2c3c38fdc817f008409d800300c6018405f87f90b86079422c80b30366081c25e85eb14c21e1ca238fda83cb02fc2e1836b0ff2008405984590366018c103813b000617ac40c8393018a298426f8225037608540f283410a1e12ac2be817703c24b3c9ed40bf8276000c05f81f705a6161c22c80c9868203220fbc0bf0726018c062819b03ee31dc6448127191a1ec464182250afa301c2b08c8683ef04ec00180bf08b20cdc1a08f9703ed07d60f881bb0afa07d410a41f7886e1b3c2f58a61071221d4426419b9a7e35ec3f78026817f04ec0fb8459001206b40cd80630422000c03080b50c7606243ed8213017e009c69f42139e5a)))) (q (q (ReplayFast.packedGroup 6 0x4a49478859025e3cba00cc0e5003233ec2c68d010002099c0138c1d0af233e400b858719e9009e65580ef02210066008800100fe039200bd1431152227c420839b0eca029c59484dd26c100560128011002a192401840158da6009cae54013802a004c2dc80708027018400a801708c201c40e7800b08a610ec22580131fa23c747e686c51e9d005688a8019039e010c00a8061002e114c21d800b08c2004c78c80331fa23f347a796cf2951010e2dc81cf002900b6004804c800300b400080111a7a00b469c802d0ef201240f48715008616dc0c786b2809334f40168009032a04cc021800f18ee004469c8001009214d43b4960103421d841b38d09102233bc03a806107220454045880b2a7a04e2024c19f002100b603d80210092003c03d8c77005a00141b3805c80f7163401285871a6634f438f804300221f7c099804918ee120c24a8d31011a19c4204892f0112251c69a96070e761d5a024c04918ee04cc0418bd8809334f4021800f013a1a4c04783f5009201ec2bc85871a66051cb6b9447093501ee00d858d004a00443f280430a6a154c2a88d331a6a1c7c39d8757129623cc44f807b0129012604e800f18ee01242788098813b010c0078f38812b15e469b408f98ee07ac021800f20e50236352846d0ee62322045c00518ed02262a88279034214c431087450af2161c2ee407b8e7614e428e4079a27a241c49d883d120a22443b383991a0e057c8ed831d02ba1c5c1d7834680ef007c029405b8042007c83940358b961cba015c05b005500960088d8100f6009401080791a7e04c400880771af653b424a8d56804b01840058d8100f234fc09880110e8622944a387ed00ee35ec0448bf10906009436680230ca635b405d8417082a0d9c00782b5006901e603c8089811201dc6bd80bd1b010226111808900221e7c098826100220d946478d811a2e192489c4089844601dc6bd80111a7e1fb40dc85871ac6059c2c78c3c80ff122c4b340778b5a01fc29a809d00ee002461e407f826200442458d8104d2067c03dc649191d01e61b58bf080ef323c098801109161fac4968911115636040d8918b17e20dac69f4075803a0082038c06100e2002c01080110d9a129a038c0610016008400884590d9a3d8c7ec8d89012901be79e8f13229e3cba000c001045101ae000818680d300040a0402d800200b2008c0010021019e000817e80cb00040854063800201da02fc0011915014e0008cd480a300040db4031800200c2027c00102f501360008088809700040a640438002046a01ec0010b9d00ee00081c4807329ec7e740379fb211647b18061001610fc4fd9084806b0014647402fa14a009e3c39062804b00040e4401f8d9a002a00ec00102c9005e000816e802b008488a80610032005c00f801d002a3f3478e80391f8e087c00591c5115e449c45d84ff088e3f4406e82a9016250f4a2991d505f203fc065855f08c20dbc7e785bd022e02a40c2401f802e088408c401d802e07ec030800b222a006422380151e3a3f340f28fd10072456200bc0610042445400c80b500263d3c78e8fdd1f9a04744a888af1172117c400882109fe459c09b8fc709b23f540a7803b0aae1efc7e7851108c20b3200ac837039e0052009c0130016005c1a288371e7a4454852814b0291005e2e2800b0c023c247b38019062e0a5c42c88b729f225447ae4013802610fc00a4013802e008400a911509fe002c00e86cd1ec6004c842401d8002058466a401788960056a238f2f09fe002c00a8f5d002641ac21d800b288e3cbc00a80011eba3cbc010814b0cb241ca00ac037001617f4223906b0cc6456c42a8923224a0d0482b4013807a36240c0400b80163cec39580128017004c1a290a7003a3d947ed8037002e01f4b5890a31caa063442c881f002a421c21c82a300161e3a00acfdb002e428c72a8859103e01f4b58818d003a3d9400a88c6803b005c03e96b108b2063200bc2890a12004e00b90a31fb6004c00190a720ea367c7ca4017802641d47ed80072d5e3752009c013000e3f6c00796b121463e5479d80350532216440b808d08b2005622582a28027001c7ed800f2d6208748518f951e7600d40d681b5213e0a64225885110b2214c010880111c220c440b88dd1006370c83f8013214e13ec7ca80071e7600d412390990a421562009c50103fe013c2ae8013054616b42c6848f14a6118420e400f80021962003c01b000e1a7484f4007800e003c83a8fdb1f2a00540018d9f214d00562708fdb0086428c00282310de622e4aa08f64800f3f6c00790751f2a001cb6f909e800f003c83a8fdb0c0e3e5491c800710b1003e7ca81eb148a428c0d681d9213e003c85387551919003e0f58a451fb608749fe916909a205b484c4007916e41d47ca8043229e429c00c90a3143a0fea000c04b000223340ab4001800e4dfc013801f00c2000417b83fd00a50006003937f0096009c1c9800103660522000c007009a01441b6805f0d7214fc29a937f0002012c013800f00e20522003c04d00a20db40258027000e005400b8403080a00bc2aa8535038e00740b58483000a01440138a3a803b0134028836d0002012c00f80612cf64ac400183c500fe52c426682df0b061dea003c04d00a20db4025801d004a05d4017806300ca49d400340658a6a014401380e8800f) (ReplayFast.packedGroup 5 0xf0c64684f929ca015c02c82672786152c63181df18010096330878308dd008e2298020803b003c01780368013002400dc00f089601c200bc0f901fa033a006cf0f294a3c32004c00f000a1434007800906720cec00d4009802a005c19b806106ce075c0048c512be20bbcb29800d0b5e0c2c8d583f1061e05440fe838b003a1704012400d802a0cec002836700c2004c049885110ba005c17c96532846008c19d80130019007600e802480473dec1c395331e29005e0308337000a0cec19c80b5002e3e5c00d821925ca2984079401b9f2e003200bc00f00c2002c0028339067602d4070885711360cdc0388483001a11c484d82b10136005ca11836f00360f4c1b5839f002a1e1c2e5401b8a6a0004055804a802f0d9c1ab8016801b0014972884d006a1f147c39073001a06b400a40058e560012003d2eb001641dc27b899e800b00146288007001e006c0028061043a0a544288801089607644ca8061005a008c03685750396202c0238134805b00b422981a6805b3e5c2c38c828047120c1b580090a4e000402f81d9003a019c0ca8461003200b435386d7021a09c402a891d0071001e002801b00be003c03081e727ce216445b804103b212e402f81e7000e008401d8023003e47142c384e320e64ff4852402d88c201840d3812d08663e5c01f40258022375402d4005800a0094030802d05ee0e4c14e801b039a076413e800103d601f40d3811102e63e5c21b80310c061d5417f402d84fa014c00d81cd03a60764000807d06ce00b460a8355114a21a4445800500a60a748128db319ca2f04659403185862234013c3d529ce0192012c6f3000b003c0024017800a005600b803118a22edc0c18015002e009c01d805f1912049c0128c07144e28ac89e8079006631ba00ac12718a2005c1da8043001e009c646968d002a3222021c01717a2314200bc0430b1e010c5db8027004a0004603858704c6320c00b87a08087009c0218c8900be049c24588c4808700ec51d859501e1009e2cb8027000216345db805f191a010c605813f181e09aa021c001015e00042c6805f0c7a164c45288a9192220d442080df045a163462c83bd00c21314b324027976e16340c180610766160c2c9836501e2013c6468c07004e01cc64d8c9118d607840b38a13027a316406a829d0e2e03e408383b70031009e027836500be009c2458c832b22050a013cc8d06ca064c6338143004e03140be8c4a80674c0c1d18197003100c602891d0804f059c04b401980320dac0138bd318c2020c0724027995600641d7801906d632ac00c801b00c205f478e80271e260d1400984591e49009e78e800b0082)) (q (ReplayFast.packedGroup 4 0x1c5c1a1808701ae1b2401280d08033001c001801508b2014c0aa836b00021d0c4548827114a222c00585a510b222dc1338c8d06ce312c0d68601000a06940378077005613e2001c005001a0064001801b0a19006600780051e0a002c006812910b222dc00d81a5057e01ba006cc51000f003417b800708b2003c00bc0050a1900361a08007068600140d4801708b2003407040178036001c0d480051e0a456c006c859116e01bc15f800f0349001e00a800d05ee57c400b81ed00aa116400a8345016a07440d68005000e13e49374017801a0bdc00483470006114c038400d802a0e4c006801901de0d041a183af074e0d9c05a8005020a005c14b4019801a0e4c00a962d06820d0c1d783a706ce0a4c05a801790b222dc0008015035a017c00294e700de2294450888b0059003622c800f0726005400282f1058a592cb16834106860ebc1d383671e0a0564000800d002e475c00c880b004e09e4acf83590052018c0e185bf0041009e405806900d6008200cc015000a14fc3e18067089657f200bc01506ce14d400c880b002e000402f81bf00d208243218c0b13fe3bba00cc535002a0d9c03380178aa6285a006c2c50032516414b8859103e214445d805f0d4e00540d6800526de009c45091a7060e0c14991801701fa0214006402d9072) (q (ReplayFast.packedGroup 3 0xf40078019002200040308007034d00060018013000a0184395833905ee11640004007803e008a002c34100070044007801900c2007c01084530896002400a80050006002a000c00d002a00140008007008a137c2bf4003802e02040b98003058a024400340018002079200cc0011fb1005e0008e12802b00047e6400d80023f5a004c0011ed9001e0008fc8800b00047ee40039e9e0006030800700a6002c000800d001e0d14004800506e6172c37b8341145a005c3c38459003a17143248a668003003c00080050a1a11640014001801e001c0aa801506d600041338c8d06ce312c001800b00a6001422c81050032) (ReplayFast.packedGroup 0 0xf0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33975 : (runProg 6 (evenMask 217) (s33975,get4 s33975 0) p33975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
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
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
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
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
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
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h82 h84 h88 h90 h92 h100 h102 h110 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R (R Z7307 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z676,Z4164,Z676,Z676⟩,⟨(R u102 Z1755 102),(R Z5060 u84 84),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2548 49),Z6136,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z153,Z3557,(R (R Z7539 u24 24) u88 88),Z153⟩,⟨Z810,Z4360,Z810,Z810⟩,⟨Z2029,(R (R (R Z5269 u36 36) u84 84) u100 100),Z2029,Z2029⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6378 u24 24) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z318 15),Z3741,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1148,Z4626,Z1148,Z1148⟩,⟨Z2176,(R (R Z5472 u36 36) u100 100),Z2176,Z2176⟩,⟨(R u49 Z2932 49),Z6703,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z500,Z3954,Z500,Z500⟩,⟨Z1482,(R (R (R Z4789 u22 22) u36 36) u100 100),Z1482,Z1482⟩,⟨(R u110 Z2381 110),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨Z3182,(R (R Z7068 u24 24) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3380,Z7356,(R u65 Z26 65)⟩,⟨(R u110 Z715 110),(R Z4206 u84 84),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1817,Z5123,Z1817,Z1817⟩,⟨(R u49 Z2608 49),(R Z6200 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z194,Z3614,(R (R Z7560 u24 24) u88 88),Z194⟩,⟨Z926,Z4460,Z926,Z926⟩,⟨(R u102 Z2070 102),(R Z5309 u84 84),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2801,Z6428,Z2801,Z2801⟩⟩,⟨⟨(R Z377 u24 24),Z3811,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1256 u26 26),Z4660,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2217,(R (R Z5664 u36 36) u100 100),Z2217,Z2217⟩,⟨(R Z2987 u26 26),(R Z6757 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z545 79),Z4020,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1527 90),Z4885,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5870,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u110 Z3219 110),Z7131,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R (R Z7408 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R u79 Z746 79),(R Z4250 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1956 102),Z5179,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2656,Z6256,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z239 65),Z3647,Z7749,(R u65 Z239 65)⟩,⟨(R (R Z992 u24 24) u28 28),Z4504,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2116,(R Z5366 u22 22),Z2116,Z2116⟩,⟨(R u127 Z2850 127),Z6568,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3854,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z4700,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2252,Z5735,Z2252,Z2252⟩,⟨(R u63 Z3036 63),Z6847,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z595,(R Z4058 u22 22),Z595,Z595⟩,⟨Z1550,(R Z4940 u22 22),Z1550,Z1550⟩,⟨Z2497,(R (R Z5976 u24 24) u88 88),Z2497,Z2497⟩,⟨(R u127 Z3249 127),(R Z7180 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3501,(R (R Z7517 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R u15 Z763 15),(R Z4296 u22 22),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R (R (R Z5212 u36 36) u84 84) u100 100),Z1977,Z1977⟩,⟨(R u49 Z2705 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3697,Z7802,(R u102 Z286 102)⟩,⟨Z1074,(R (R Z4561 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2151,(R Z5404 u22 22),Z2151,Z2151⟩,⟨Z2896,Z6632,Z2896,Z2896⟩⟩,⟨⟨Z463,Z3881,Z463,Z463⟩,⟨Z1381,Z4740,Z1381,Z1381⟩,⟨Z2312,(R (R (R Z5772 u36 36) u100 100) u124 124),Z2312,Z2312⟩,⟨(R Z3097 u28 28),(R (R Z6954 u24 24) u88 88),(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R u15 Z622 15),Z4112,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1656 u88 88),Z5011,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2532 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3267 63),(R Z7243 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3324,(R (R Z7312 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R Z695 u46 46),Z4172,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1765,(R Z5066 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2568 113),Z6163,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z164 u36 36),Z3572,(R (R Z7545 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4426,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,(R (R (R Z5273 u36 36) u84 84) u100 100),Z2040,Z2040⟩,⟨(R u102 Z2782 102),(R (R Z6390 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z334 79),Z3760,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1154 u24 24),Z4634,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u110 Z2180 110),(R (R Z5598 u36 36) u100 100),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u113 Z2947 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u90 Z505 90),(R Z3982 u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1494,(R (R Z4849 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u110 Z2386 110),Z5839,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R Z3198 u46 46),(R (R Z7086 u24 24) u88 88),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3399,Z7371,(R u65 Z30 65)⟩,⟨(R u15 Z727 15),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1892 u38 38),(R (R Z5138 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2622 113),(R Z6208 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3618,Z7591,(R u1 Z206 1)⟩,⟨Z941,Z4470,Z941,Z941⟩,⟨(R Z2081 u100 100),(R Z5316 u22 22),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2820 63),Z6503,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z390,Z3823,Z390,Z390⟩,⟨(R u90 Z1264 90),(R Z4668 u124 124),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2230,(R (R Z5671 u36 36) u100 100),Z2230,Z2230⟩,⟨(R Z2991 u26 26),(R (R Z6779 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 Z556 79),Z4028,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1532 90),(R Z4904 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5890,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3225,Z7139,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R (R Z7490 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z750 79),(R Z4266 u22 22),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1960 102),(R (R Z5193 u22 22) u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2665,Z6272,Z2665,Z2665⟩⟩,⟨⟨Z258,Z3668,Z7756,Z258⟩,⟨Z1038,(R (R Z4514 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2131,(R Z5372 u22 22),Z2131,Z2131⟩,⟨Z2860,Z6584,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,Z4710,Z1341,Z1341⟩,⟨Z2261,(R Z5752 u124 124),Z2261,Z2261⟩,⟨(R u127 Z3061 127),(R Z6884 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u92 Z603 92),Z4074,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4946 u22 22),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z5996,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,(R (R Z7522 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u15 Z767 15),(R Z4304 u22 22),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1989,(R Z5241 u84 84),Z1989,Z1989⟩,⟨(R u49 Z2719 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z290,Z3706,Z7825,Z290⟩,⟨Z1112,(R (R Z4574 u36 36) u100 100),Z1112,Z1112⟩,⟨Z2164,(R (R Z5413 u22 22) u124 124),Z2164,Z2164⟩,⟨(R Z2907 u88 88),Z6649,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z480 u26 26),Z3886,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 Z1426 92),Z4757,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2319 u46 46),(R (R Z5776 u36 36) u100 100),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3136 63),Z6987,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4122 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5016 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2536 113),Z6068,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),(R Z7255 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3328,(R (R Z7317 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u110 Z706 110),Z4180,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1788 u36 36),(R Z5072 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2573 113),(R Z6176 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z172,Z3589,(R (R Z7550 u24 24) u88 88),Z172⟩,⟨(R u113 (R u65 Z857 65) 113),Z4442,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5294 u84 84),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u102 Z2791 102),(R (R Z6396 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3764,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1174,(R Z4644 u124 124),Z1174,Z1174⟩,⟨Z2189,(R (R Z5613 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u113 Z2956 113),(R Z6731 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3998,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1499,(R (R Z4861 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u110 Z2390 110),(R Z5850 u124 124),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u110 Z3209 110),(R (R Z7090 u24 24) u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z7380,Z35⟩,⟨(R u15 Z734 15),(R Z4232 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1899 102),(R (R Z5150 u36 36) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2633 113),(R Z6227 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,Z7691,(R u1 Z213 1)⟩,⟨(R Z965 u84 84),Z4486,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2095,(R Z5345 u22 22),Z2095,Z2095⟩,⟨(R u63 Z2826 63),Z6543,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z402 u88 88),Z3829,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1271 90),Z4682,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2240,(R (R Z5709 u36 36) u100 100),Z2240,Z2240⟩,⟨(R u90 Z3010 90),(R (R Z6797 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z569,Z4038,Z569,Z569⟩,⟨(R u90 Z1538 90),Z4917,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2476 u46 46),Z5930,(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨(R u63 Z3237 63),Z7157,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R (R Z7496 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R u79 Z754 79),(R (R (R Z4276 u22 22) u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u110 (R u102 Z1964 102) 110),(R (R (R (R Z5198 u22 22) u36 36) u84 84) u100 100),(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6292,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3684,Z7767,(R (R Z272 u22 22) u38 38)⟩,⟨Z1052,Z4534,Z1052,Z1052⟩,⟨Z2136,(R (R (R Z5377 u22 22) u36 36) u100 100),Z2136,Z2136⟩,⟨(R Z2881 u24 24),Z6603,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1361,Z4718,Z1361,Z1361⟩,⟨Z2275,(R (R Z5764 u36 36) u100 100),Z2275,Z2275⟩,⟨Z3073,(R Z6907 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4084 u36 36) u100 100),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4951 u22 22),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),Z6012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,(R (R Z7526 u24 24) u88 88),(R u65 Z126 65)⟩,⟨(R u79 Z787 79),Z4320,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2015,(R Z5254 u84 84),Z2015,Z2015⟩,⟨(R u113 Z2738 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z294,Z3721,Z7841,Z294⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4579 u36 36) u100 100),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u110 Z2168 110),Z5457,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R Z2911 u88 88),Z6668,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z484 u26 26),(R Z3911 u22 22),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1452,(R (R Z4768 u22 22) u84 84),Z1452,Z1452⟩,⟨(R u110 Z2331 110),(R (R Z5780 u36 36) u100 100),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3151 127),(R Z7046 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4140,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5020 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2540 113),Z6100,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3292 127),(R Z7278 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7343,(R u65 Z22 65)⟩,⟨Z711,(R (R Z4190 u22 22) u84 84),Z711,Z711⟩,⟨(R Z1812 u100 100),(R Z5084 u22 22),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2595 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3596,(R (R Z7555 u24 24) u88 88),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z888 u26 26),Z4452,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z2060 102),(R Z5299 u84 84),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u102 Z2795 102),Z6412,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z353,Z3773,Z353,Z353⟩,⟨(R Z1180 u88 88),Z4650,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2209,Z5639,Z2209,Z2209⟩,⟨Z2966,Z6742,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z531 15),Z4006,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1510,(R (R Z4865 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u110 Z2397 110),(R Z5858 u124 124),(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3214,Z7101,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3439,(R (R Z7400 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z742 79),(R Z4240 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1951 102),(R (R Z5154 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2645,(R (R Z6238 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z227 65),Z3641,Z7724,(R u65 Z227 65)⟩,⟨Z973,Z4496,Z973,Z973⟩,⟨Z2109,(R (R Z5361 u22 22) u124 124),Z2109,Z2109⟩,⟨(R u127 Z2841 127),Z6552,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z406,Z3842,Z406,Z406⟩,⟨(R u92 (R u90 Z1317 90) 92),Z4690,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2245,(R (R Z5713 u36 36) u100 100),Z2245,Z2245⟩,⟨(R u63 Z3023 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z589 u28 28),Z4050,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1542,(R Z4930 u84 84),Z1542,Z1542⟩,⟨(R u110 Z2491 110),Z5968,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨(R u63 Z3242 63),Z7164,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R (R Z7513 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u15 Z759 15),(R Z4288 u22 22),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R (R Z5204 u22 22) u84 84),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6312,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩⟩,⟨⟨Z281,Z3690,Z7782,Z281⟩,⟨Z1064,Z4550,Z1064,Z1064⟩,⟨Z2144,(R (R (R Z5381 u22 22) u36 36) u100 100),Z2144,Z2144⟩,⟨(R Z2885 u24 24),Z6611,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3876,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1370 92),Z4728,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2292 u100 100) u124 124),(R (R Z5768 u36 36) u100 100),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨(R Z3093 u28 28),(R (R Z6946 u24 24) u88 88),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u92 Z611 92),Z4100,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1629 u28 28),(R (R Z5002 u36 36) u100 100),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2528 113),(R Z6036 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3536,(R (R Z7532 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R u79 Z791 79),Z4344,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2024,(R Z5261 u84 84),Z2024,Z2024⟩,⟨Z2753,(R (R Z6373 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z308 15),Z3733,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1129,(R (R Z4587 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2172,(R (R Z5468 u36 36) u100 100),Z2172,Z2172⟩,⟨(R u49 Z2926 49),Z6683,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u90 Z491 90),Z3942,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1470,(R Z4777 u84 84),Z1470,Z1470⟩,⟨(R u110 (R u102 Z2376 102) 110),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3163 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4152 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5051,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2544 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3299 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R (R Z7309 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z688,Z4166,Z688,Z688⟩,⟨(R u102 Z1756 102),(R Z5061 u84 84),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2549 49),Z6139,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z158,Z3559,(R (R Z7541 u24 24) u88 88),Z158⟩,⟨Z811,(R Z4364 u124 124),Z811,Z811⟩,⟨Z2030,(R (R (R Z5270 u36 36) u84 84) u100 100),Z2030,Z2030⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6380 u24 24) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z320 15),Z3756,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1150 u24 24),Z4628,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2177,Z5495,Z2177,Z2177⟩,⟨(R u113 Z2940 113),Z6712,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3955,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1490,(R (R Z4803 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5819,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨Z3186,Z7081,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3392,Z7360,(R u65 Z27 65)⟩,⟨(R u110 Z716 110),(R Z4208 u84 84),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1871,(R (R Z5128 u36 36) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2609 49),(R Z6203 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R (R Z7564 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z937,(R Z4464 u124 124),Z937,Z937⟩,⟨(R u102 Z2071 102),(R (R Z5310 u84 84) u124 124),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2806,Z6444,Z2806,Z2806⟩⟩,⟨⟨(R Z378 u24 24),Z3813,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1259 u26 26),Z4661,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2218,(R (R Z5665 u36 36) u100 100),Z2218,Z2218⟩,⟨(R Z2988 u26 26),(R (R Z6765 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z550 79),Z4022,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1528,Z4886,Z1528,Z1528⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5872 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3220 110),Z7132,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,Z7439,(R u1 Z44 1)⟩,⟨(R u79 Z747 79),(R Z4256 u22 22),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1957 102),(R Z5188 u124 124),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2658,Z6260,Z2658,Z2658⟩⟩,⟨⟨Z244,Z3661,Z7752,Z244⟩,⟨(R (R Z995 u24 24) u28 28),(R Z4506 u124 124),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2122,(R Z5367 u22 22),Z2122,Z2122⟩,⟨(R u127 Z2852 127),Z6572,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3858,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z4704 u124 124),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2254,Z5739,Z2254,Z2254⟩,⟨(R u63 Z3037 63),Z6864,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4060 u22 22),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4941 u22 22),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2505,Z5990,Z2505,Z2505⟩,⟨(R u127 Z3250 127),(R Z7181 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3505,(R (R Z7519 u24 24) u88 88),(R u1 Z102 1)⟩,⟨(R u15 Z764 15),(R Z4298 u22 22),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1978,(R Z5235 u84 84),Z1978,Z1978⟩,⟨(R u49 Z2706 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z287,Z3701,Z7811,Z287⟩,⟨Z1075,(R (R Z4564 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2152,(R Z5405 u22 22),Z2152,Z2152⟩,⟨Z2897,Z6636,Z2897,Z2897⟩⟩,⟨⟨Z466,Z3882,Z466,Z466⟩,⟨Z1393,(R (R Z4741 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2313,(R (R Z5773 u36 36) u100 100),Z2313,Z2313⟩,⟨Z3124,(R (R Z6956 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z630 15),(R Z4114 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1659,(R (R Z5013 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2533 113),Z6052,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),(R Z7251 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3325,(R (R Z7313 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z702,Z4174,Z702,Z702⟩,⟨Z1783,(R Z5069 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2569 113),Z6164,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z165 u36 36),Z3575,(R (R Z7546 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4432 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2050,(R (R (R Z5274 u36 36) u84 84) u100 100),Z2050,Z2050⟩,⟨(R u102 Z2787 102),(R (R Z6392 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3761,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1167,Z4636,Z1167,Z1167⟩,⟨(R u110 Z2181 110),(R (R Z5609 u36 36) u100 100),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u113 Z2952 113),Z6721,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z507,(R Z3986 u22 22),Z507,Z507⟩,⟨Z1495,Z4852,Z1495,Z1495⟩,⟨(R u110 Z2387 110),(R Z5841 u124 124),(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R Z3200 u46 46),(R (R Z7087 u24 24) u88 88),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z7375,(R u65 Z31 65)⟩,⟨(R u15 Z730 15),(R (R (R Z4215 u36 36) u84 84) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),Z5144,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2623 113),(R Z6212 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3619,Z7596,(R u1 Z207 1)⟩,⟨Z960,(R (R Z4476 u36 36) u100 100),Z960,Z960⟩,⟨Z2083,(R (R (R Z5317 u22 22) u36 36) u100 100),Z2083,Z2083⟩,⟨(R u63 Z2821 63),Z6536,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z392,Z3826,Z392,Z392⟩,⟨(R u90 Z1265 90),Z4676,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2236,Z5694,Z2236,Z2236⟩,⟨(R u90 Z2998 90),(R (R Z6793 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z557 79),Z4030,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1533 90),(R Z4905 u22 22),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5898 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),Z7144,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R (R Z7491 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z751 79),(R Z4268 u22 22),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 (R u102 Z1961 102) 110),(R (R Z5195 u22 22) u84 84),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R Z2668 u36 36),Z6276,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R Z268 u22 22),Z3670,Z7758,(R Z268 u22 22)⟩,⟨(R Z1046 u22 22),(R (R Z4516 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2133,(R (R (R Z5374 u22 22) u36 36) u100 100),Z2133,Z2133⟩,⟨Z2862,Z6596,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z437 65),Z3863,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,Z4712,Z1355,Z1355⟩,⟨(R Z2266 u36 36),(R (R Z5761 u36 36) u100 100),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u127 Z3062 127),Z6891,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z604,Z4076,Z604,Z604⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4948 u22 22),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),Z5998,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R (R Z7523 u24 24) u88 88),(R u65 Z116 65)⟩,⟨(R u15 Z768 15),(R (R Z4306 u22 22) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2001,(R Z5243 u84 84),Z2001,Z2001⟩,⟨(R u113 Z2727 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3716,Z7826,(R u102 Z291 102)⟩,⟨Z1122,(R (R Z4576 u36 36) u100 100),Z1122,Z1122⟩,⟨Z2165,(R Z5414 u22 22),Z2165,Z2165⟩,⟨(R Z2908 u88 88),Z6652,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z481,Z3902,Z481,Z481⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z4758 u36 36) u100 100),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u110 Z2326 110),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3137 63),Z7026,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4124 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5017 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2537 113),Z6076,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3272 63),(R Z7256 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3352,(R (R Z7318 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u110 Z707 110),(R Z4184 u124 124),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R Z1789 u36 36),(R Z5077 u22 22),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2575 113),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z178,Z3591,(R (R Z7551 u24 24) u88 88),Z178⟩,⟨(R (R Z885 u22 22) u26 26),Z4444,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z2054 u38 38),(R Z5295 u84 84),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2792,(R (R Z6398 u24 24) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z344 79),Z3765,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1176 u88 88),Z4646,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2191,(R (R Z5614 u36 36) u100 100),Z2191,Z2191⟩,⟨(R u113 Z2958 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4000,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1500,(R (R Z4862 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u110 (R u102 Z2391 102) 110),Z5851,(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u110 Z3211 110),(R (R Z7092 u24 24) u88 88),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,Z7382,(R u1 Z36 1)⟩,⟨(R u15 Z735 15),(R Z4234 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1900 102),(R (R Z5151 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2634 113),(R Z6228 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,Z7692,(R u65 Z221 65)⟩,⟨(R Z966 u84 84),Z4488,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2099,(R (R Z5350 u22 22) u124 124),Z2099,Z2099⟩,⟨(R u127 Z2834 127),Z6544,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3830,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1273,Z4684,Z1273,Z1273⟩,⟨Z2241,(R (R Z5710 u36 36) u100 100),Z2241,Z2241⟩,⟨(R u90 Z3011 90),(R (R Z6798 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z576,(R Z4044 u124 124),Z576,Z576⟩,⟨(R u90 Z1539 90),(R Z4919 u124 124),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2477 u46 46),Z5934,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3238 63),Z7158,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3489,(R (R Z7498 u24 24) u88 88),(R Z87 u82 82)⟩,⟨(R u79 Z755 79),(R Z4282 u22 22),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R (R Z5200 u22 22) u84 84),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6294 u24 24) u88 88),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨Z275,Z3686,Z7768,Z275⟩,⟨Z1053,Z4538,Z1053,Z1053⟩,⟨Z2138,(R (R (R Z5378 u22 22) u36 36) u100 100),Z2138,Z2138⟩,⟨(R Z2882 u24 24),Z6604,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3873,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1364 u28 28),Z4720,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2281,(R (R Z5765 u36 36) u100 100),Z2281,Z2281⟩,⟨Z3082,(R Z6910 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u92 Z608 92),Z4092,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1606,(R (R Z4956 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2525 113),Z6022,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3522,(R (R Z7528 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u79 Z788 79),(R (R Z4330 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2016,(R Z5255 u84 84),Z2016,Z2016⟩,⟨(R u113 Z2739 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3722,Z7847,Z300⟩,⟨(R Z1126 u88 88),(R (R Z4580 u36 36) u100 100),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u110 Z2169 110),(R (R Z5465 u36 36) u100 100),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z2912,Z6669,Z2912,Z2912⟩⟩,⟨⟨(R Z485 u26 26),Z3914,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1456,(R Z4771 u84 84),Z1456,Z1456⟩,⟨Z2339,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2339,Z2339⟩,⟨(R u127 Z3152 127),(R Z7047 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4142,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5040 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2541,(R Z6104 u82 82),Z2541,Z2541⟩,⟨(R u127 Z3293 127),(R Z7282 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,Z7345,(R u65 Z23 65)⟩,⟨(R u110 Z712 110),(R (R Z4192 u22 22) u84 84),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R Z1813 u100 100),(R (R Z5086 u22 22) u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2596 49),(R Z6184 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3602,(R (R Z7556 u24 24) u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z889 u22 22) u26 26),Z4454,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2064,(R Z5303 u84 84),Z2064,Z2064⟩,⟨(R u102 Z2796 102),Z6416,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z357,Z3774,Z357,Z357⟩,⟨Z1181,Z4652,Z1181,Z1181⟩,⟨Z2210,(R (R Z5653 u36 36) u100 100),Z2210,Z2210⟩,⟨Z2971,Z6747,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4010 u36 36) u100 100),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1516,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1516,Z1516⟩,⟨Z2401,Z5859,Z2401,Z2401⟩,⟨(R u110 Z3215 110),Z7106,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R (R Z7401 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z743 79),(R Z4242 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R (R Z5155 u36 36) u100 100) u124 124),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨Z2647,(R (R Z6240 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3642,Z7736,(R u65 Z232 65)⟩,⟨Z974,Z4498,Z974,Z974⟩,⟨Z2110,(R Z5362 u22 22),Z2110,Z2110⟩,⟨(R u127 Z2846 127),Z6559,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3847,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z4692,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2246,(R (R Z5714 u36 36) u100 100),Z2246,Z2246⟩,⟨(R u63 Z3024 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z590 u28 28),Z4051,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u90 Z1543 90),(R Z4933 u84 84),(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u110 Z2492 110),(R (R Z5973 u24 24) u88 88),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨(R u63 Z3245 63),Z7171,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R (R Z7514 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u15 Z760 15),(R Z4290 u22 22),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1969 102),(R (R Z5205 u22 22) u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6328,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z282 102),Z3691,Z7786,(R u102 Z282 102)⟩,⟨Z1070,(R (R Z4557 u36 36) u100 100),Z1070,Z1070⟩,⟨Z2145,(R Z5399 u22 22),Z2145,Z2145⟩,⟨Z2886,Z6612,Z2886,Z2886⟩⟩,⟨⟨Z455,Z3878,Z455,Z455⟩,⟨(R u92 Z1371 92),(R Z4730 u124 124),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z5769 u36 36) u100 100),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨(R Z3094 u28 28),(R (R Z6948 u24 24) u88 88),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z613,Z4104,Z613,Z613⟩,⟨(R Z1630 u24 24),Z5007,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2529 113),Z6040,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z139,Z3542,(R (R Z7534 u24 24) u88 88),Z139⟩,⟨(R u79 Z792 79),Z4348,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2025,(R Z5264 u84 84),Z2025,Z2025⟩,⟨Z2755,(R (R Z6374 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3735,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1141,(R (R Z4588 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u110 Z2173 110),(R (R Z5469 u36 36) u100 100),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u49 Z2927 49),Z6684,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3946,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1471,(R Z4780 u84 84),Z1471,Z1471⟩,⟨(R u110 Z2377 110),(R (R Z5785 u36 36) u100 100),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3166 127),Z7058,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4158,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5054 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2545 49),Z6120,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3300 127),Z7296,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3321,(R (R Z7310 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R Z693 u46 46),Z4168,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u102 Z1757 102),(R Z5062 u84 84),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2550 49),Z6144,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z162,Z3560,(R (R Z7543 u24 24) u88 88),Z162⟩,⟨(R u49 (R u1 Z821 1) 49),Z4422,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2038,(R (R (R Z5271 u36 36) u84 84) u100 100),Z2038,Z2038⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6382 u24 24) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z328 79),Z3758,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1151 u24 24),Z4630,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2178,Z5587,Z2178,Z2178⟩,⟨(R u113 Z2943 113),Z6713,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u90 Z502 90),Z3976,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1491,(R (R Z4828 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u110 (R u102 Z2383 102) 110),Z5820,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨Z3188,(R (R Z7084 u24 24) u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3395,Z7361,(R u65 Z28 65)⟩,⟨(R u110 Z717 110),(R Z4210 u84 84),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1885,Z5134,Z1885,Z1885⟩,⟨(R u49 Z2610 49),(R Z6204 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3616,(R (R Z7565 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z938,Z4466,Z938,Z938⟩,⟨(R u102 Z2072 102),(R Z5311 u84 84),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z2814 63),Z6495,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z380,Z3816,Z380,Z380⟩,⟨(R Z1260 u26 26),Z4662,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2224,(R (R Z5668 u36 36) u100 100),Z2224,Z2224⟩,⟨(R Z2989 u26 26),Z6772,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z551 79),Z4024,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1530,(R Z4887 u124 124),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5874,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u110 Z3222 110),Z7134,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z7452,(R u1 Z45 1)⟩,⟨(R u79 Z748 79),(R Z4262 u22 22),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5189,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2660,Z6264,Z2660,Z2660⟩⟩,⟨⟨Z247,Z3663,Z7753,Z247⟩,⟨Z1023,Z4510,Z1023,Z1023⟩,⟨Z2125,(R Z5369 u22 22),Z2125,Z2125⟩,⟨Z2855,Z6576,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z421 1),Z3859,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z4706,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2255,(R Z5748 u124 124),Z2255,Z2255⟩,⟨(R u127 Z3056 127),Z6866,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z600,Z4064,Z600,Z600⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z4942 u22 22) u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),Z5992,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),(R Z7186 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3506,(R (R Z7520 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R u15 Z765 15),(R Z4300 u22 22),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1980,(R (R (R Z5237 u36 36) u84 84) u100 100),Z1980,Z1980⟩,⟨(R u49 Z2707 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3703,Z7817,(R u102 Z288 102)⟩,⟨Z1110,(R (R Z4568 u36 36) u100 100),Z1110,Z1110⟩,⟨Z2156,(R (R Z5406 u22 22) u124 124),Z2156,Z2156⟩,⟨Z2902,Z6647,Z2902,Z2902⟩⟩,⟨⟨Z470,Z3883,Z470,Z470⟩,⟨(R u92 (R u90 Z1421 90) 92),Z4747,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R Z2317 u46 46),(R (R Z5774 u36 36) u100 100),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3127 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4116 u124 124),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5014 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2534 113),Z6063,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),(R Z7252 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3326,(R (R Z7314 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u110 Z704 110),Z4176,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1786 u36 36),(R Z5070 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2570 113),Z6168,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3578,(R (R Z7547 u24 24) u88 88),(R Z166 u36 36)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4438,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R (R Z5275 u36 36) u84 84) u100 100) u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2789 102),(R (R Z6394 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3762,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1168,Z4638,Z1168,Z1168⟩,⟨Z2182,(R (R Z5610 u36 36) u100 100),Z2182,Z2182⟩,⟨(R u113 Z2953 113),Z6723,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,(R Z3988 u22 22),Z512,Z512⟩,⟨Z1496,Z4855,Z1496,Z1496⟩,⟨(R u110 (R u102 Z2388 102) 110),Z5847,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R Z3201 u46 46),(R (R Z7088 u24 24) u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,Z7376,(R u65 Z32 65)⟩,⟨(R u15 Z731 15),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),(R Z5146 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2624 113),(R Z6216 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3620,Z7617,(R u1 Z211 1)⟩,⟨Z961,Z4482,Z961,Z961⟩,⟨Z2084,(R Z5326 u22 22),Z2084,Z2084⟩,⟨(R u63 Z2823 63),Z6539,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z397,Z3827,Z397,Z397⟩,⟨(R u90 Z1267 90),Z4678,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2237,Z5704,Z2237,Z2237⟩,⟨(R u90 Z3001 90),(R (R Z6795 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z565,Z4032,Z565,Z565⟩,⟨Z1535,Z4910,Z1535,Z1535⟩,⟨Z2454,(R (R Z5899 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u63 Z3234 63),Z7146,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R (R Z7494 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z752 79),(R Z4270 u22 22),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1962 102),(R (R Z5196 u22 22) u84 84),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2670 u36 36),Z6283,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z269 u38 38),Z3680,Z7760,(R Z269 u38 38)⟩,⟨(R Z1048 u22 22),Z4522,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2134,(R (R (R Z5375 u22 22) u36 36) u100 100),Z2134,Z2134⟩,⟨Z2871,Z6597,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z440 65),Z3864,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,(R Z4714 u124 124),Z1356,Z1356⟩,⟨Z2269,(R (R Z5762 u36 36) u100 100),Z2269,Z2269⟩,⟨(R u127 Z3063 127),Z6894,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u92 Z605 92),Z4078,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4949 u22 22),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2515 49),Z6002,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3514,(R (R Z7524 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u79 Z785 79),(R (R Z4308 u22 22) u124 124),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2002,(R Z5247 u84 84),Z2002,Z2002⟩,⟨(R u113 Z2731 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3718,Z7832,(R u102 Z292 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4577 u36 36) u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2166,(R (R Z5417 u22 22) u124 124),Z2166,Z2166⟩,⟨(R Z2909 u88 88),Z6656,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z482 u26 26),(R Z3907 u84 84),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R (R u92 (R Z1445 u84 84) 92) u124 124),Z4761,(R (R u92 (R Z1445 u84 84) 92) u124 124),(R (R u92 (R Z1445 u84 84) 92) u124 124)⟩,⟨(R u110 Z2327 110),(R (R Z5778 u36 36) u100 100),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3139 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4126 u22 22),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5018 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6080,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),(R Z7273 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,(R (R Z7319 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z708,Z4186,Z708,Z708⟩,⟨Z1808,(R (R (R Z5078 u22 22) u36 36) u100 100),Z1808,Z1808⟩,⟨(R Z2593 u82 82),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R Z188 u84 84),Z3593,(R (R Z7552 u24 24) u88 88),(R Z188 u84 84)⟩,⟨(R (R Z886 u22 22) u26 26),Z4448,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z2058 102),(R (R Z5296 u84 84) u124 124),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u102 Z2793 102),(R (R Z6399 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3769,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),Z4648,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2198,(R (R (R Z5615 u36 36) u100 100) u124 124),Z2198,Z2198⟩,⟨Z2961,Z6738,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),Z4002,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1503,(R (R Z4863 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u110 (R u102 Z2392 102) 110),Z5853,(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3212,(R (R Z7093 u24 24) u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,Z7387,(R u1 Z37 1)⟩,⟨(R u15 Z737 15),(R Z4236 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1901 102),(R (R Z5152 u36 36) u100 100),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2635 113),(R Z6232 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,Z7696,(R u65 Z225 65)⟩,⟨(R Z967 u84 84),Z4490,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2107,(R Z5352 u22 22),Z2107,Z2107⟩,⟨(R u127 Z2837 127),Z6547,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3831,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1287,(R Z4686 u124 124),Z1287,Z1287⟩,⟨Z2242,(R (R Z5711 u36 36) u100 100),Z2242,Z2242⟩,⟨(R Z3012 u124 124),(R (R Z6799 u24 24) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z580,Z4046,Z580,Z580⟩,⟨Z1540,(R (R Z4921 u22 22) u84 84),Z1540,Z1540⟩,⟨(R Z2478 u46 46),Z5950,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R u63 Z3239 63),Z7160,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R (R Z7499 u24 24) u88 88),Z88⟩,⟨(R u79 Z757 79),(R Z4284 u22 22),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1966 102),(R (R Z5201 u22 22) u84 84),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z6296 u24 24) u88 88),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z276,Z3688,Z7777,Z276⟩,⟨Z1057,Z4542,Z1057,Z1057⟩,⟨Z2139,(R (R (R Z5379 u22 22) u36 36) u100 100),Z2139,Z2139⟩,⟨(R Z2883 u24 24),Z6607,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3874,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1366 u28 28),(R Z4724 u124 124),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R (R Z5766 u36 36) u100 100) u124 124),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨Z3085,(R (R Z6918 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z609,Z4096,Z609,Z609⟩,⟨(R (R Z1627 u24 24) u28 28),Z4999,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2526 113),Z6024,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3524,(R (R Z7529 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u79 Z789 79),(R (R Z4332 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2019,(R Z5257 u84 84),Z2019,Z2019⟩,⟨(R u113 Z2744 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3724,Z7848,(R u15 Z302 15)⟩,⟨(R Z1127 u82 82),(R (R (R Z4584 u36 36) u100 100) u124 124),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2170,(R (R Z5466 u36 36) u100 100),Z2170,Z2170⟩,⟨(R u49 Z2920 49),Z6672,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3927,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1464,(R Z4773 u84 84),Z1464,Z1464⟩,⟨Z2347,(R (R Z5782 u36 36) u100 100),Z2347,Z2347⟩,⟨(R u127 Z3153 127),(R Z7048 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4144,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1712,Z5043,Z1712,Z1712⟩,⟨(R u49 Z2542 49),Z6108,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3294 127),(R Z7291 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7348,(R u65 Z24 65)⟩,⟨(R u110 Z713 110),(R Z4202 u84 84),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R Z1814 u100 100),(R (R Z5092 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),(R Z6195 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3604,(R (R Z7558 u24 24) u88 88),(R (R Z192 u84 84) u100 100)⟩,⟨Z917,Z4456,Z917,Z917⟩,⟨Z2065,(R Z5307 u84 84),Z2065,Z2065⟩,⟨(R u102 Z2798 102),Z6420,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z366,Z3794,Z366,Z366⟩,⟨Z1235,Z4654,Z1235,Z1235⟩,⟨Z2212,Z5659,Z2212,Z2212⟩,⟨Z2976,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4012 u36 36) u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z4867 u36 36) u100 100),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5860 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u110 Z3217 110),Z7128,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R (R Z7404 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R u79 Z744 79),(R Z4244 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1953 102),(R (R Z5156 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2652,Z6244,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z237 65),Z3644,Z7740,(R u65 Z237 65)⟩,⟨Z980,Z4500,Z980,Z980⟩,⟨Z2112,(R (R (R Z5363 u22 22) u36 36) u100 100),Z2112,Z2112⟩,⟨(R u127 Z2847 127),Z6563,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3848,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1320 90),Z4696,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2248,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2248,Z2248⟩,⟨(R u63 Z3025 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z591 u28 28),Z4052,(R Z591 u28 28),(R Z591 u28 28)⟩,⟨(R u90 Z1544 90),(R (R Z4935 u84 84) u124 124),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u110 Z2493 110),(R (R Z5974 u24 24) u88 88),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨(R u63 Z3247 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,(R (R Z7515 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R u15 Z761 15),(R Z4292 u22 22),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u110 (R u102 Z1970 102) 110),(R (R (R Z5206 u22 22) u84 84) u124 124),(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2700,Z6332,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z283 102),Z3694,Z7790,(R u102 Z283 102)⟩,⟨Z1071,(R (R Z4558 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2146,(R (R Z5401 u22 22) u124 124),Z2146,Z2146⟩,⟨Z2888,Z6619,Z2888,Z2888⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨(R u92 Z1375 92),(R Z4732 u124 124),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z5770 u36 36) u100 100),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨(R Z3095 u28 28),(R (R Z6949 u24 24) u88 88),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,⟨(R (R Z1631 u24 24) u28 28),Z5008,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2530 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z141,Z3543,(R (R Z7536 u24 24) u88 88),Z141⟩,⟨(R u79 Z793 79),Z4352,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2027,(R Z5265 u84 84),Z2027,Z2027⟩,⟨Z2764,(R (R Z6375 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z314 15),Z3737,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1142,Z4622,Z1142,Z1142⟩,⟨(R u110 Z2174 110),(R (R Z5470 u36 36) u100 100),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u49 Z2929 49),Z6685,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u90 Z497 90),Z3950,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1478,(R Z4783 u84 84),Z1478,Z1478⟩,⟨(R u110 (R u102 Z2379 102) 110),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨Z3175,Z7062,Z3175,Z3175⟩⟩,⟨⟨Z669,Z4160,Z669,Z669⟩,⟨(R Z1736 u36 36),Z5055,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2546 49),Z6131,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3316 u124 124),Z7299,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3323,(R (R Z7311 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R Z694 u46 46),Z4170,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1762 u100 100),(R (R (R Z5063 u36 36) u84 84) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2551 49),Z6148,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3561,(R (R Z7544 u24 24) u88 88),(R Z163 u36 36)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4424,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,(R (R (R Z5272 u36 36) u84 84) u100 100),Z2039,Z2039⟩,⟨Z2781,(R (R Z6384 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u79 Z331 79),Z3759,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1153 u24 24),Z4632,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u110 Z2179 110),(R (R Z5588 u36 36) u100 100),(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u113 Z2946 113),(R Z6714 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u90 Z504 90),Z3978,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1493,(R (R Z4839 u36 36) u100 100),Z1493,Z1493⟩,⟨(R u110 (R u102 Z2385 102) 110),(R Z5821 u124 124),(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨Z3195,(R (R Z7085 u24 24) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3397,Z7365,(R u65 Z29 65)⟩,⟨Z718,(R (R (R Z4213 u36 36) u84 84) u100 100),Z718,Z718⟩,⟨Z1886,(R Z5136 u124 124),Z1886,Z1886⟩,⟨(R u113 Z2621 113),(R Z6207 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3617,(R (R Z7566 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z940,Z4468,Z940,Z940⟩,⟨Z2076,(R Z5315 u22 22),Z2076,Z2076⟩,⟨(R u63 Z2815 63),Z6500,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z386,Z3817,Z386,Z386⟩,⟨(R u90 Z1262 90),Z4664,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2229,(R (R Z5669 u36 36) u100 100),Z2229,Z2229⟩,⟨(R Z2990 u26 26),Z6776,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4026,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1531 90),Z4888,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5886 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3223 110),Z7136,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,Z7478,(R u65 Z62 65)⟩,⟨(R u79 Z749 79),(R Z4264 u22 22),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5192 u124 124),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2662,Z6268,Z2662,Z2662⟩⟩,⟨⟨Z249,Z3665,Z7754,Z249⟩,⟨Z1037,Z4512,Z1037,Z1037⟩,⟨Z2130,(R (R Z5371 u22 22) u124 124),Z2130,Z2130⟩,⟨Z2859,Z6580,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z426 1),Z3860,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4708,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2258,Z5749,Z2258,Z2258⟩,⟨(R u127 Z3057 127),Z6873,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u92 Z601 92),Z4072,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4945 u22 22),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2510 49),Z5994,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3508,(R (R Z7521 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u15 Z766 15),(R Z4302 u22 22),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1983,(R Z5240 u84 84),Z1983,Z1983⟩,⟨(R u49 Z2717 49),(R (R Z6359 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3704,Z7822,(R u102 Z289 102)⟩,⟨Z1111,(R (R Z4572 u36 36) u100 100),Z1111,Z1111⟩,⟨(R u110 Z2163 110),(R Z5409 u22 22),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z2906,Z6648,Z2906,Z2906⟩⟩,⟨⟨Z472,Z3885,Z472,Z472⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z4751 u84 84),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R Z2318 u46 46),(R (R Z5775 u36 36) u100 100),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3128 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z633 15),Z4120,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5015 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2535 113),Z6064,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3270 63),(R Z7254 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,(R (R Z7315 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z705,Z4178,Z705,Z705⟩,⟨(R Z1787 u36 36),(R (R Z5071 u84 84) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2572 113),(R Z6172 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3579,(R (R Z7549 u24 24) u88 88),(R Z167 u36 36)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4440,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z5276 u36 36) u84 84) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2790,(R (R Z6395 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z341 79),Z3763,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1171,Z4640,Z1171,Z1171⟩,⟨Z2186,(R (R Z5611 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u113 Z2955 113),Z6729,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3992,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1497,(R (R Z4860 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z5848 u124 124),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨Z3208,(R (R Z7089 u24 24) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z7378,(R u65 Z34 65)⟩,⟨(R u15 Z732 15),(R Z4224 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R (R Z5149 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2632 113),(R Z6223 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3632,Z7622,(R u1 Z212 1)⟩,⟨(R Z964 u84 84),Z4484,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2089,(R (R (R Z5342 u22 22) u36 36) u100 100),Z2089,Z2089⟩,⟨(R u63 Z2824 63),Z6540,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3828,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1268 90),Z4680,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2238,(R Z5707 u124 124),Z2238,Z2238⟩,⟨(R u90 Z3009 90),(R (R Z6796 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z567,Z4034,Z567,Z567⟩,⟨(R u90 Z1537 90),(R (R Z4911 u36 36) u100 100),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R Z2475 u46 46),Z5918,(R Z2475 u46 46),(R Z2475 u46 46)⟩,⟨(R u63 Z3235 63),Z7152,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R (R Z7495 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u79 Z753 79),(R (R (R Z4274 u22 22) u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1963 102),(R (R Z5197 u22 22) u84 84),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2671 u36 36),Z6288,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3682,Z7762,(R (R Z270 u22 22) u38 38)⟩,⟨Z1051,Z4530,Z1051,Z1051⟩,⟨Z2135,(R (R (R Z5376 u22 22) u36 36) u100 100),Z2135,Z2135⟩,⟨Z2880,Z6600,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z441 65),Z3866,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,(R Z4716 u124 124),Z1357,Z1357⟩,⟨Z2272,(R (R Z5763 u36 36) u100 100),Z2272,Z2272⟩,⟨(R Z3068 u124 124),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z606,(R (R Z4081 u36 36) u100 100),Z606,Z606⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4950 u22 22) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2518 49),Z6008,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3517,(R (R Z7525 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R u79 Z786 79),(R Z4310 u22 22),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2009,(R (R (R Z5248 u36 36) u84 84) u100 100),Z2009,Z2009⟩,⟨(R u113 Z2733 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3719,Z7836,(R u102 Z293 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4578 u36 36) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u110 Z2167 110),(R (R Z5454 u36 36) u100 100),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R Z2910 u88 88),Z6667,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z483 u26 26),(R Z3910 u22 22),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1447,Z4765,Z1447,Z1447⟩,⟨(R u110 Z2328 110),(R (R Z5779 u36 36) u100 100),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3140 63),(R Z7043 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4138,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5019 u36 36) u100 100) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2539 113),Z6084,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3274 63),(R Z7275 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z7324,(R u65 Z21 65)⟩,⟨(R u110 Z710 110),Z4188,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1809,(R Z5081 u22 22),Z1809,Z1809⟩,⟨Z2594,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2594,Z2594⟩⟩,⟨⟨(R Z189 u100 100),Z3595,(R (R Z7554 u24 24) u88 88),(R Z189 u100 100)⟩,⟨(R Z887 u22 22),Z4450,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z2059 102),(R Z5297 u84 84),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2794,(R (R Z6400 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z349,Z3771,Z349,Z349⟩,⟨(R Z1179 u88 88),Z4649,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2204,(R (R Z5616 u36 36) u100 100),Z2204,Z2204⟩,⟨Z2965,Z6741,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z524 15),Z4004,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1504,(R (R Z4864 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u110 (R u102 Z2394 102) 110),Z5857,(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨(R u110 Z3213 110),(R (R Z7094 u24 24) u88 88),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,(R (R Z7398 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u15 Z741 15),(R Z4238 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R (R Z5153 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2636 113),Z6236,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,Z7722,(R u65 Z226 65)⟩,⟨Z969,Z4494,Z969,Z969⟩,⟨Z2108,(R (R (R Z5353 u22 22) u36 36) u100 100),Z2108,Z2108⟩,⟨(R u127 Z2840 127),Z6548,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3832,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z4688 u124 124),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2243,(R (R Z5712 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3018,(R (R Z6801 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z588 u28 28),Z4048,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨Z1541,(R (R (R Z4927 u36 36) u84 84) u100 100),Z1541,Z1541⟩,⟨Z2479,Z5954,Z2479,Z2479⟩,⟨(R u63 Z3241 63),Z7162,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R (R Z7512 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z758,(R Z4286 u22 22),Z758,Z758⟩,⟨(R u110 (R u102 Z1967 102) 110),(R (R Z5202 u22 22) u84 84),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6300,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z277 102),Z3689,Z7781,(R u102 Z277 102)⟩,⟨Z1063,(R Z4546 u124 124),Z1063,Z1063⟩,⟨Z2140,(R (R (R (R Z5380 u22 22) u36 36) u100 100) u124 124),Z2140,Z2140⟩,⟨(R Z2884 u24 24),Z6608,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1369 92),Z4726,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2291 u124 124),(R (R Z5767 u36 36) u100 100),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3092,(R (R Z6932 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u92 Z610 92),Z4098,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5000 u124 124),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2527 113),Z6032,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3525,(R (R Z7530 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u79 Z790 79),Z4340,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2022,(R (R (R Z5258 u36 36) u84 84) u100 100),Z2022,Z2022⟩,⟨(R u113 Z2745 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3726,Z7852,(R u15 Z305 15)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z4585 u36 36) u100 100),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2171,(R (R Z5467 u36 36) u100 100),Z2171,Z2171⟩,⟨(R u49 Z2921 49),Z6679,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z489,Z3931,Z489,Z489⟩,⟨Z1465,(R (R (R Z4774 u36 36) u84 84) u100 100),Z1465,Z1465⟩,⟨(R u110 Z2375 110),(R (R Z5783 u36 36) u100 100),(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u127 Z3154 127),(R Z7052 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4146,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5044,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2543 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3298 127),(R Z7292 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,Z7351,(R u65 Z25 65)⟩,⟨Z714,(R Z4204 u84 84),Z714,Z714⟩,⟨(R Z1815 u100 100),(R (R Z5117 u36 36) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),(R Z6196 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3613,(R (R Z7559 u24 24) u88 88),(R (R Z193 u84 84) u100 100)⟩,⟨Z922,Z4458,Z922,Z922⟩,⟨Z2066,(R (R Z5308 u84 84) u124 124),Z2066,Z2066⟩,⟨(R u102 Z2799 102),Z6424,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z374 u24 24),Z3810,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1247,Z4656,Z1247,Z1247⟩,⟨Z2214,(R Z5661 u124 124),Z2214,Z2214⟩,⟨Z2977,(R Z6754 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z544 79),Z4018,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z4876,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5869 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3218,Z7130,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R (R Z7406 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z745 79),(R (R Z4248 u84 84) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5175,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨Z2654,Z6252,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z238 65),Z3645,Z7747,(R u65 Z238 65)⟩,⟨Z986,Z4502,Z986,Z986⟩,⟨Z2113,(R Z5365 u22 22),Z2113,Z2113⟩,⟨(R u127 Z2849 127),Z6564,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3849,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1324 90),Z4698,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2249,(R (R Z5716 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u63 Z3031 63),Z6842,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u92 Z594 92),(R Z4056 u84 84),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u90 Z1545 90),(R Z4939 u22 22),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u110 Z2494 110),(R (R Z5975 u24 24) u88 88),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u127 Z3248 127),(R Z7177 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R (R Z7516 u24 24) u88 88),(R u1 Z100 1)⟩,⟨(R u15 Z762 15),(R Z4294 u22 22),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1973 102),(R (R Z5207 u22 22) u84 84),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2701 49),Z6348,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z285,Z3696,Z7796,Z285⟩,⟨Z1072,(R (R Z4560 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2150,(R Z5402 u22 22),Z2150,Z2150⟩,⟨Z2891,Z6628,Z2891,Z2891⟩⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,⟨(R u92 Z1376 92),Z4733,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2295,(R (R Z5771 u36 36) u100 100),Z2295,Z2295⟩,⟨(R Z3096 u28 28),(R (R Z6952 u24 24) u88 88),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R u15 Z621 15),Z4108,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u92 Z1645 92),(R Z5010 u124 124),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2531 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z7241 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z146,Z3553,(R (R Z7537 u24 24) u88 88),Z146⟩,⟨(R u79 Z794 79),Z4356,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2028,(R Z5267 u84 84),Z2028,Z2028⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6376 u24 24) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z315 15),Z3739,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1145,Z4624,Z1145,Z1145⟩,⟨(R u110 Z2175 110),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u49 Z2930 49),Z6688,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3951,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1481,(R Z4788 u22 22),Z1481,Z1481⟩,⟨(R u110 Z2380 110),(R (R Z5787 u36 36) u100 100),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3177,Z7067,Z3177,Z3177⟩⟩,⟨⟨Z671,Z4162,Z671,Z671⟩,⟨(R Z1737 u38 38),(R (R Z5057 u22 22) u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2547 49),Z6132,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3317,Z7305,Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33975 ok33975)
