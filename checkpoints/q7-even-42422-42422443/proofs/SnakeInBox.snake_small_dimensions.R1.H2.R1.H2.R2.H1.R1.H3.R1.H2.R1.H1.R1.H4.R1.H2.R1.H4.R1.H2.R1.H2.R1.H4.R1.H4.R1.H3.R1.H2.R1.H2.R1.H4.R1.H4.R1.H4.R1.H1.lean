import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
private def s36260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326265) (lf 8707754996888236507156) (lf 57349)) (node (lf 4362346513) (lf 981868287690473488) (lf 4362346513) (lf 4362346513)) (node (lf 1459221259480481796) (lf 6863008545114027376684) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429788193594314408036) (lf 972880879511134268) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 756688309476966532) (lf 3211625) (lf 8707746001783609655338) (lf 756688309476966532)) (node (lf 129204361715851) (lf 7516831760) (lf 129204361715851) (lf 129204361715851)) (node (lf 1728595) (lf 9150449851752004452406) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1098993765584617535) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182728842672787832836) (lf 13087146000) (lf 7305793462074738245692) (lf 10182728842672787832836)) (node (lf 12282388627) (lf 8043645190834743672856) (lf 12282388627) (lf 12282388627)) (node (lf 16711884953) (lf 891787499385962504) (lf 16711884953) (lf 16711884953)) (node (lf 70926889558077) (lf 1044909887320424456) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 8043618171440365453450) (lf 94565516730412) (lf 9003056058540317540434) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 85769423945756) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 972858889748545556) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 8707709956493916209164) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597579) (lf 3227973) (lf 9003074038853966594068) (lf 1597579)) (node (lf 1368103) (lf 819747494782369808) (lf 1368103) (lf 1368103)) (node (lf 1777863) (lf 7896071249239915102252) (lf 1777863) (lf 1777863)) (node (lf 7584211023) (lf 972885278027612228) (lf 7584211023) (lf 7584211023))) (node (node (lf 15944059559941) (lf 3277173) (lf 7231970451485188653106) (lf 15944059559941)) (node (lf 7315234829) (lf 6862891440528599253016) (lf 7315234829) (lf 7315234829)) (node (lf 5973368853) (lf 102262098362426) (lf 5973368853) (lf 5973368853)) (node (lf 2039929) (lf 1062977062656868415) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 1135014318682636312) (lf 8117540273311982485564) (lf 5838921751)) (node (lf 16443220117) (lf 1116976278525444120) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956382669815962) (lf 666609717040283660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719085) (lf 8117477194329896861704) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521223348365) (lf 878304194132918326) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559227) (lf 9297933724652820332584) (lf 12953559227) (lf 12953559227)) (node (lf 7047274567) (lf 891817740720455718) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 8707836057283482812428) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3440975) (lf 8560136018197622521894) (lf 1613957)) (node (lf 1035927981531660455) (lf 981879282806915088) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1044953874094915720) (lf 9298140892434703007788) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8255348851) (lf 1004418178912763974) (lf 8255348851) (lf 8255348851))) (node (node (lf 1140973575) (lf 3359103) (lf 945859281344233528) (lf 1140973575)) (node (lf 131403384971431) (lf 9150341748868272947224) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852302357) (lf 9298276011418640646208) (lf 7852302357) (lf 7852302357)) (node (lf 141303956283609) (lf 8559919828922833928200) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48932092846089) (lf 878297596123529256) (lf 8117513256112264724548) (lf 48932092846089)) (node (lf 9076653868811560468630) (lf 6715389547731715719196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138553297944732) (lf 972854491702034444) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056887) (lf 7748299120674179547148) (lf 1056887) (lf 1056887))) (node (node (lf 270363) (lf 105560632983587) (lf 270363) (lf 270363)) (node (lf 12684992669) (lf 7084387486198430908456) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642281) (lf 1004423674591936554) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 7969759133148945661972) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3490139) (lf 7748434245155675324458) (lf 1122313)) (node (lf 15637749927) (lf 100062001020944) (lf 15637749927) (lf 15637749927)) (node (lf 14832722061) (lf 9298023799943902789678) (lf 14832722061) (lf 14832722061)) (node (lf 68727597867123) (lf 972888576562495562) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 107212852920336) (lf 1098987168514752568) (lf 3422724115)) (node (lf 7583686673) (lf 783709904489005080) (lf 7583686673) (lf 7583686673)) (node (lf 9076798001593970114710) (lf 136347495825504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 8707610875103090622472) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 1135014319756378152) (lf 8707836089169320017990) (lf 1269787)) (node (lf 33539064487963) (lf 7084387479601361141788) (lf 33539064487963) (lf 33539064487963)) (node (lf 942183) (lf 860285395295158292) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 9002776796880513089548) (lf 2023647) (lf 2023647))) (node (node (lf 1269903) (lf 119859854573658) (lf 1269903) (lf 1269903)) (node (lf 141300197728417) (lf 9150548923247225389096) (lf 141300197728417) (lf 141300197728417)) (node (lf 7315742795) (lf 108864469516344) (lf 7315742795) (lf 7315742795)) (node (lf 3178801) (lf 1062930883168108564) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548869) (lf 3522875) (lf 8117513229723985657876) (lf 548869)) (node (lf 12953329821) (lf 1134990677302771728) (lf 12953329821) (lf 12953329821)) (node (lf 56630687948871) (lf 8043600165833586163756) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788191944845590572) (lf 1004423675799896124) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5033385995) (lf 3342697) (lf 7969939289228668715050) (lf 5033385995)) (node (lf 1053937981860438154) (lf 119853210615824) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 102158438020456222074355730) (lf 100063075106870) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798647) (lf 1044953867785855064) (lf 7986798647) (lf 7986798647))) (node (node (lf 86321931657349) (lf 878294296514854936) (lf 8560172059089269456956) (lf 86321931657349)) (node (lf 16308920467) (lf 9298023787849274884120) (lf 16308920467) (lf 16308920467)) (node (lf 67626072694859) (lf 972852292678778888) (lf 67626072694859) (lf 67626072694859)) (node (lf 68726792364093) (lf 7453331357280361742344) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 1116999921515298860) (lf 9003056061838852423768) (lf 51129237020685)) (node (lf 35738222026797) (lf 1134992876326748188) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852630117) (lf 1044940126843371540) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 7969876222341210996748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 801731996895559718) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 963862685005709328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564253833) (lf 9150449846254446313516) (lf 14564253833) (lf 14564253833)) (node (lf 7449927727) (lf 1004423676336767044) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887652997286160605194) (lf 3424633) (lf 8560136024794692288562) (lf 9887652997286160605194)) (node (lf 15906218155) (lf 702645112269930520) (lf 15906218155) (lf 15906218155)) (node (lf 7852417093) (lf 105559559356480) (lf 7852417093) (lf 7852417093)) (node (lf 66528305946681) (lf 1099005865245966440) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429659287) (lf 878301993364799516) (lf 8560280145480326545468) (lf 14429659287)) (node (lf 31339772796967) (lf 9298275989428408090648) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 860280996711710732) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224522429) (lf 8117540244724680163336) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 121506840682637) (lf 981891933365026870) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107373) (lf 783718700582027304) (lf 12685107373) (lf 12685107373)) (node (lf 16577798375) (lf 1004423674323501094) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 9003001976861882023948) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3195219) (lf 8560172046994641551398) (lf 2617319431)) (node (lf 1384489) (lf 1135001672419213328) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063694914) (lf 1116987273641852972) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7718199347) (lf 1004423676470984774) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 3473791) (lf 1062952873400696888) (lf 5301723147)) (node (lf 1071961176664260750) (lf 6862963498122637312024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 138546787385422) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284712) (lf 666607515399782408) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 84628054252200188107194376) (lf 864783491928686632) (lf 8117540277710028996676) (lf 84628054252200188107194376)) (node (lf 31339772715033) (lf 7895981168451274506268) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 1044940126306500620) (lf 778319) (lf 778319)) (node (lf 974959) (lf 8707529812508821061644) (lf 974959) (lf 974959))) (node (node (lf 221199) (lf 117660831105102) (lf 221199) (lf 221199)) (node (lf 9298023808194401632412) (lf 9297996775047603634216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13282196222757368004648) (lf 882803389875388466) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440927) (lf 801722101290909716) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9739988966106397196292) (lf 3440993) (lf 882798990016839722) (lf 9739988966106397196292)) (node (lf 1400875) (lf 864793387331960848) (lf 1400875) (lf 1400875)) (node (lf 1941725) (lf 9298140893534214635566) (lf 1941725) (lf 1941725)) (node (lf 8121131109) (lf 1044957722653294666) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403094675) (lf 94562496643088) (lf 990907372917112888) (lf 10403094675)) (node (lf 4362444817) (lf 6863008534118911098904) (lf 4362444817) (lf 4362444817)) (node (lf 5973401625) (lf 630578720997998600) (lf 5973401625) (lf 5973401625)) (node (lf 16980599003) (lf 8117333079141820743688) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 819749693805658147) (lf 8117513259410799607882) (lf 6107144219)) (node (lf 67623924949019) (lf 9150422815860589019164) (lf 67623924949019) (lf 67623924949019)) (node (lf 106994141370981130044981282) (lf 846758100181942292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 891789696731381772) (lf 2105473) (lf 2105473))) (node (node (lf 1564823) (lf 138551552344160) (lf 1564823) (lf 1564823)) (node (lf 1153027620231151776) (lf 1134999473396383784) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040960235) (lf 122610311200824) (lf 16040960235) (lf 16040960235)) (node (lf 3227955) (lf 7453331363877431509012) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 8117540251321749930004) (lf 1106053)) (node (lf 352291) (lf 819740897712504848) (lf 352291) (lf 352291)) (node (lf 12027736550504384708614) (lf 9297978762848117375020) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726061) (lf 1099000917242314812) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476770955) (lf 3260781) (lf 8707836073776157229098) (lf 11476770955)) (node (lf 4094009387) (lf 136347495694352) (lf 4094009387) (lf 4094009387)) (node (lf 1089990970954113218) (lf 864793388271534138) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 1062972122102333528) (lf 16712130775) (lf 16712130775))) (node (node (lf 702645114753925252) (lf 878304192119652376) (lf 8707755018878469062716) (lf 702645114753925252)) (node (lf 1548467) (lf 963853889584152600) (lf 1548467) (lf 1548467)) (node (lf 104576584825608357357961242) (lf 1044940126038065160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 8560136001704948105224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280084) (lf 878307492130979886) (lf 9003074085033454960744) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 6862963506918730334248) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580645) (lf 1062972117538930708) (lf 16443580645) (lf 16443580645)) (node (lf 3260675) (lf 9002893890470824935436) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3342663) (lf 882796790993584166) (lf 4630683653)) (node (lf 127005338443943) (lf 1116985074618007568) (lf 127005338443943) (lf 127005338443943)) (node (lf 1613961) (lf 1116987273641574444) (lf 1613961) (lf 1613961)) (node (lf 131407344877742) (lf 1062957277017636932) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10537246859) (lf 3219847) (lf 9002893911361545863218) (lf 10537246859)) (node (lf 15906349229) (lf 6420223625954293252120) (lf 15906349229) (lf 15906349229)) (node (lf 7852499033) (lf 981890278326222912) (lf 7852499033) (lf 7852499033)) (node (lf 113643749955258445950812216) (lf 1099008066416705644) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14429642887) (lf 981891931620196380) (lf 9003056046445689634876) (lf 14429642887)) (node (lf 65424767508519) (lf 6862945485923151052828) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389402717) (lf 882782499154460684) (lf 8389402717) (lf 8389402717)) (node (lf 139104127525053) (lf 9003001974662858768392) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121508719730837) (lf 1135014320695902262) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021037) (lf 6863008542915004121128) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911015) (lf 1062972118746890278) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 747678905762365460) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 8560235097389424853030) (lf 10134560903)) (node (lf 31338833174537) (lf 963865983540641808) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772377291) (lf 7896026214343152943150) (lf 15772377291) (lf 15772377291)) (node (lf 16443662515) (lf 1062958376529264710) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 107213658325027) (lf 945863679390810168) (lf 9346855575561)) (node (lf 4362461229) (lf 8043555118842196099096) (lf 4362461229) (lf 4362461229)) (node (lf 103367511432038939215151126) (lf 9298140915524447191126) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410180968664) (lf 8117233999950018412552) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 119307817394325) (lf 981891932425502760) (lf 8560280149878373056580) (lf 119307817394325)) (node (lf 66524816023593) (lf 9150359765465805717532) (lf 66524816023593) (lf 66524816023593)) (node (lf 12986944728738600517664) (lf 1062926485121916940) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105583) (lf 7969741114352389636108) (lf 2105583) (lf 2105583))) (node (node (lf 516111) (lf 138551552344142) (lf 516111) (lf 516111)) (node (lf 516143) (lf 864783493874843688) (lf 516143) (lf 516143)) (node (lf 136904835915945) (lf 990889780932476978) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211559) (lf 846758097833099284) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740061028098951421956) (lf 3539297) (lf 1062942977796014122) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 105558351282192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832672909) (lf 1116988373153480750) (lf 14832672909) (lf 14832672909)) (node (lf 16980549875) (lf 1099000918181838922) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 107214866432016) (lf 1062968266563715128) (lf 12013756563)) (node (lf 7583834153) (lf 9150404799263056248856) (lf 7583834153) (lf 7583834153)) (node (lf 8120967257) (lf 860280996443275272) (lf 8120967257) (lf 8120967257)) (node (lf 16846250203) (lf 8117369107938839773192) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 864785690750451747) (lf 9003074068540780544074) (lf 10537361547)) (node (lf 94905178124557991190806554) (lf 864776897878818844) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 1004410478975811604) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 1062926485121597452) (lf 8658067521) (lf 8658067521))) (node (node (lf 1318945) (lf 702645106632753168) (lf 1318945) (lf 1318945)) (node (lf 581699) (lf 6715398563727063498796) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 129749620613176) (lf 16040943787) (lf 16040943787)) (node (lf 3359031) (lf 8707709960891962720276) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 8560280123490093989908) (lf 1138823)) (node (lf 1876137) (lf 85769423388688) (lf 1876137) (lf 1876137)) (node (lf 1035945575395639430) (lf 837764096207568940) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484269) (lf 909834889686761540) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624500363) (lf 3375473) (lf 9003074050948594499626) (lf 13624500363)) (node (lf 59927477723179) (lf 1135043453861691408) (lf 59927477723179) (lf 59927477723179)) (node (lf 8929206034056095482002) (lf 9298023806540972556346) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 1044957723861254236) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 981891931351760920) (lf 7969939299124273365052) (lf 3691192343)) (node (lf 2007219) (lf 981868289167409176) (lf 2007219) (lf 2007219)) (node (lf 9224371956933029675210) (lf 1062924286098661384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 8117450172732132589576) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86322065875085) (lf 107214061436974) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 8043555127638289121320) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547845) (lf 105014500982822) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 8560235083095773691916) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3260747) (lf 1044926379994841126) (lf 10000375941)) (node (lf 127005875364007) (lf 837764092583575568) (lf 127005875364007) (lf 127005875364007)) (node (lf 1908953) (lf 9150548925446248644652) (lf 1908953) (lf 1908953)) (node (lf 7584194665) (lf 1098986069003329604) (lf 7584194665) (lf 7584194665))) (node (node (lf 11611119757) (lf 3416479) (lf 8707836078174203740210) (lf 11611119757)) (node (lf 3154468903) (lf 756688305516773400) (lf 3154468903) (lf 3154468903)) (node (lf 7852466197) (lf 1116998268757999680) (lf 7852466197) (lf 7852466197)) (node (lf 136905775554793) (lf 6936606350433440595976) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 13745439023113) (lf 1135014318951071772) (lf 8707755023276515573828) (lf 13745439023113)) (node (lf 855784546461073558) (lf 756690506821730332) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353243) (lf 1004411577950584844) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513899808129212) (lf 666609714423037964) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8117414157133615939732) (lf 107214866743354) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980123837) (lf 819747497601056808) (lf 16980123837) (lf 16980123837)) (node (lf 9076870068535266164902) (lf 882798991828877354) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375385) (lf 8560036929110215540756) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355835527) (lf 3277145) (lf 9002983976757023670310) (lf 13355835527)) (node (lf 7046897705) (lf 1116988373152940048) (lf 7046897705) (lf 7046897705)) (node (lf 1810635) (lf 837765195719196718) (lf 1810635) (lf 1810635)) (node (lf 16846315699) (lf 1098987168514957382) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 119859854393379) (lf 1062957271447273528) (lf 10035172900632860393480)) (node (lf 3154452497) (lf 9297933715856727310360) (lf 3154452497) (lf 3154452497)) (node (lf 9076798002144061571270) (lf 1117010363386036310) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615707) (lf 747672308692598792) (lf 8389615707) (lf 8389615707))) (node (node (lf 972865490711134356) (lf 107213658914856) (lf 9003074065242245660740) (lf 972865490711134356)) (node (lf 11511308769138242404392) (lf 783712104586002460) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 843877) (lf 860278798225293332) (lf 843877) (lf 843877)) (node (lf 2056431) (lf 7231889365801174908940) (lf 2056431) (lf 2056431))) (node (node (lf 1319055) (lf 117660831318102) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 92365419823144) (lf 1564847) (lf 1564847)) (node (lf 15638241449) (lf 1099000916571226162) (lf 15638241449) (lf 15638241449)) (node (lf 3244331) (lf 945837291111645204) (lf 3244331) (lf 3244331)))) (node (node (node (lf 92919001325701) (lf 3260771) (lf 8117414162626811232298) (lf 92919001325701)) (node (lf 102815948431499) (lf 105560632983568) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322920488879339946054) (lf 7896071254737473241142) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16980549861) (lf 1044950569250971730) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 13086867472) (lf 1098999263142838328) (lf 1220629)) (node (lf 1466419) (lf 837753101091291160) (lf 1466419) (lf 1466419)) (node (lf 12691900407449987498008) (lf 882810539452432392) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2072701) (lf 909801896486043656) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 963877534184423468) (lf 9002984000946279481426) (lf 14698111123)) (node (lf 138001260109995) (lf 8043744272225569259548) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 909808494965243924) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 7748479264659274694668) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 819738698689216528) (lf 6509830173) (lf 6509830173)) (node (lf 1630403) (lf 783720899605282860) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 882808887433527356) (lf 1941613) (lf 1941613)) (node (lf 3178809) (lf 8117450179329202356244) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 90117) (lf 3359035) (lf 9002902902068126203924) (lf 90117)) (node (lf 6509830161) (lf 83569326358544) (lf 6509830161) (lf 6509830161)) (node (lf 1876165) (lf 7084369473998944649260) (lf 1876165) (lf 1876165)) (node (lf 110016824881924623630630956) (lf 972880879981101116) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1138699) (lf 3228009) (lf 9002893906963499352106) (lf 1138699)) (node (lf 129205167022219) (lf 117654187327504) (lf 129205167022219) (lf 129205167022219)) (node (lf 6107619411) (lf 9298023804341949300790) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 1099000918718709842) (lf 8121147479) (lf 8121147479))) (node (node (lf 86321931657363) (lf 136352529055760) (lf 7748515319844572790844) (lf 86321931657363)) (node (lf 16308953267) (lf 864774697781821464) (lf 16308953267) (lf 16308953267)) (node (lf 136354006220952) (lf 909832137216704520) (lf 136354006220952) (lf 136354006220952)) (node (lf 68727329366109) (lf 1062924286098341896) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 107213927350316) (lf 8560280160873489334360) (lf 1286173)) (node (lf 9224227824150619963546) (lf 1116978477548699676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 1004421474092253204) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 9002857861673805905932) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597587) (lf 3293509) (lf 765703199876530214) (lf 1597587)) (node (lf 30239724216359) (lf 837761893560287248) (lf 30239724216359) (lf 30239724216359)) (node (lf 1908935) (lf 8043645201829859950636) (lf 1908935) (lf 1908935)) (node (lf 7584210991) (lf 1004421477313478724) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740957921293) (lf 3252619) (lf 7748479285549995622450) (lf 24740957921293)) (node (lf 59927477723149) (lf 7084252369413516525592) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241804357) (lf 1135009369001033786) (lf 6241804357) (lf 6241804357)) (node (lf 66528440393785) (lf 1062977068226936936) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10268893331) (lf 878294296783290396) (lf 8560262131081817030716) (lf 10268893331)) (node (lf 2007189) (lf 1134990677303361560) (lf 2007189) (lf 2007189)) (node (lf 1810525) (lf 1004384090159480844) (lf 1810525) (lf 1810525)) (node (lf 141304224719069) (lf 8117513223126915891208) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 103914654638229) (lf 878307492667850806) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115557187757) (lf 6715398561528040243240) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047274535) (lf 1004418176765280294) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 9002983962463372509196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3457359) (lf 8707709970787567370278) (lf 1105927)) (node (lf 1035923583082487942) (lf 94564442800144) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663051) (lf 94565516967980) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 972886377539240006) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 3383707) (lf 972880879511109688) (lf 3154255887)) (node (lf 131403384971407) (lf 9297915701458217795608) (lf 131403384971407) (lf 131403384971407)) (node (lf 12544308438262711205956) (lf 117654187327566) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 136905641238745) (lf 8707493781512778776584) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84628054144109948558278664) (lf 878301994170105896) (lf 8560235113882099269700) (lf 84628054144109948558278664)) (node (lf 35737953558569) (lf 6862963500321660567580) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 1004421473555382284) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 7969660049559096819724) (lf 1007735) (lf 1007735))) (node (node (lf 270359) (lf 105560633008192) (lf 270359) (lf 270359)) (node (lf 16980091053) (lf 837761896110571560) (lf 16980091053) (lf 16980091053)) (node (lf 13282196226605860044900) (lf 1044940128319766570) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3490077) (lf 8117333085738890510356) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 7969795174040592597034) (lf 13745036271623)) (node (lf 128104447402121) (lf 100063074762768) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810629) (lf 963865984212058158) (lf 1810629) (lf 1810629)) (node (lf 8121131123) (lf 990902975072010314) (lf 8121131123) (lf 8121131123))) (node (node (lf 5570207763) (lf 92363473354768) (lf 972888576092618808) (lf 5570207763)) (node (lf 4362444841) (lf 783709905562746904) (lf 4362444841) (lf 4362444841)) (node (lf 1777753) (lf 138546787516512) (lf 1777753) (lf 1777753)) (node (lf 114248065300118170422165562) (lf 9002758780282980319240) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 1946378259) (lf 783720896249823267) (lf 9002983994349209714758) (lf 1946378259)) (node (lf 67624059232307) (lf 8043618171436002656284) (lf 67624059232307) (lf 67624059232307)) (node (lf 942187) (lf 1004400583371014164) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 7969795157547918180364) (lf 2023615) (lf 2023615))) (node (node (lf 1564827) (lf 1135026965952036954) (lf 1564827) (lf 1564827)) (node (lf 106115624304800) (lf 981877085260431400) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315742763) (lf 122609640030264) (lf 7315742763) (lf 7315742763)) (node (lf 3326257) (lf 1098959680723943444) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 90119) (lf 3178813) (lf 8560235087493820203028) (lf 90119)) (node (lf 12953329817) (lf 756690501989793808) (lf 12953329817) (lf 12953329817)) (node (lf 12027736550504854511682) (lf 819749696624312364) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314358828) (lf 1044940129527726140) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 5033517067) (lf 3178861) (lf 8117513241818613563434) (lf 5033517067)) (node (lf 1053944578930204810) (lf 119854284357648) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133605361377491) (lf 1116992771199860790) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 1044957723592818776) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537345173) (lf 878296495538143256) (lf 8707746011679214305340) (lf 10537345173)) (node (lf 133602945163411) (lf 83569326800920) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033349713947) (lf 1004421473286946824) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672658419804) (lf 7748479262460251439112) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 1135014320024813612) (lf 9003074076237361938520) (lf 51131384569877)) (node (lf 35738222026781) (lf 9298275991627431346204) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 1044916484390510612) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 8117450174931155845132) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 7969795171841569341478) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 981877083783626768) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15637995657) (lf 9298023798844391161900) (lf 15637995657) (lf 15637995657)) (node (lf 7449731119) (lf 1044942878508122180) (lf 7449731119) (lf 7449731119))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 8707709977384637136946) (lf 9887652997285959254020)) (node (lf 103915460059277) (lf 9150287705672744402968) (lf 103915460059277) (lf 103915460059277)) (node (lf 5570600981) (lf 105560633098304) (lf 5570600981) (lf 5570600981)) (node (lf 70926621024313) (lf 1099005860212703327) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12282159251) (lf 878304192388087836) (lf 8707854098070271393852) (lf 12282159251)) (node (lf 31339772796951) (lf 6346436651858344083484) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369947) (lf 105012756152332) (lf 8389369947) (lf 8389369947)) (node (lf 139104664527069) (lf 8560262102494514708488) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121508719763613) (lf 107214598307894) (lf 121508719763613) (lf 121508719763613)) (node (lf 12685107357) (lf 783718701655769128) (lf 12685107357) (lf 12685107357)) (node (lf 15638257863) (lf 1044940128051331110) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 8707908114877520871436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 9002893904764476096550) (lf 4764803079)) (node (lf 3825541159) (lf 819750793317302288) (lf 3825541159) (lf 3825541159)) (node (lf 12175256455500754599946) (lf 1135001672419770412) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577896691) (lf 1044943978019749958) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 3506559) (lf 1098981670956531768) (lf 5301985295)) (node (lf 1071961176664227982) (lf 7084324427007554584600) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587207) (lf 136347495825486) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284696) (lf 6936642379230459625480) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84122774184073) (lf 878307491728326696) (lf 8560262135479863541828) (lf 84122774184073)) (node (lf 66524279136297) (lf 8043555121041219354652) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 1044912086343999500) (lf 1827035) (lf 1827035)) (node (lf 115457138689183988937637950) (lf 9002677717688710758412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 516123) (lf 119859854393422) (lf 516123) (lf 516123)) (node (lf 532543) (lf 864783492666884136) (lf 532543) (lf 532543)) (node (lf 13282196226605860044840) (lf 1004410480989077554) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490079) (lf 7748434233061047418900) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 972870983906426922) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 102261024309264) (lf 32438747504683) (lf 32438747504683)) (node (lf 1810573) (lf 95665028595758) (lf 1810573) (lf 1810573)) (node (lf 13724936103172250681444) (lf 1062960569982378058) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12013707411) (lf 107213926793232) (lf 1098993765584617528) (lf 12013707411)) (node (lf 7583834157) (lf 7084369463003828371480) (lf 7583834157) (lf 7583834157)) (node (lf 66526963769431) (lf 860268901815189512) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 8707628889501600137224) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107127827) (lf 819749694678155308) (lf 9002956974950468698186) (lf 6107127827)) (node (lf 94902964506261946789871642) (lf 9297996768450533867548) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1892581) (lf 1004406080929234964) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 972854491232010252) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826967) (lf 136352529055856) (lf 1826967) (lf 1826967)) (node (lf 140750441922720) (lf 1116985074618597416) (lf 140750441922720) (lf 140750441922720)) (node (lf 16846266603) (lf 127556167467064) (lf 16846266603) (lf 16846266603)) (node (lf 3277107) (lf 7969840197942238478356) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 8560262109091584475156) (lf 1138821)) (node (lf 417827) (lf 837755296490422288) (lf 417827) (lf 417827)) (node (lf 98531217821735768159698950) (lf 7084387488397454164012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484325) (lf 891820491177246788) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3309933) (lf 9002983978956046925866) (lf 13624254603)) (node (lf 3020251149) (lf 138546787385360) (lf 3020251149) (lf 3020251149)) (node (lf 981902380672499858) (lf 864793389479493690) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 1098997064119550015) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 878307490654584856) (lf 7969903270327254335548) (lf 1237015)) (node (lf 12685041813) (lf 963853890657894424) (lf 12685041813) (lf 12685041813)) (node (lf 121510733439179) (lf 1044909887320743944) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852565098911132447113276) (lf 8707709954294892953608) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736280076) (lf 107214061289518) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 7084324435803647606824) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908965) (lf 1099000914557960212) (lf 1908965) (lf 1908965)) (node (lf 3285391) (lf 8707754992490189996044) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 3162443) (lf 891803990382542886) (lf 9463472261)) (node (lf 100616656707719) (lf 1134999473395925008) (lf 100616656707719) (lf 100616656707719)) (node (lf 15638143173) (lf 1135001672419491884) (lf 15638143173) (lf 15638143173)) (node (lf 62129856946281) (lf 1062957271447494724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11610988683) (lf 3244411) (lf 8117513246216660074546) (lf 11610988683)) (node (lf 15906218125) (lf 6715371531134182948888) (lf 15906218125) (lf 15906218125)) (node (lf 6241853461) (lf 981890279399964736) (lf 6241853461) (lf 6241853461)) (node (lf 113643491687329514818043960) (lf 5460866824533992112136) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429905047) (lf 107212853477404) (lf 9003074060844199149628) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 7084306414808068325404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321693) (lf 1004410478438940684) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131228) (lf 8707908112678497615880) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121508719730829) (lf 107214866595898) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 7084369471799921393704) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781959) (lf 1098983323579875366) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 6936723450620822208532) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 9002956955159259398182) (lf 11208302727)) (node (lf 57728185999399) (lf 981880382318559248) (lf 57728185999399) (lf 57728185999399)) (node (lf 14698504331) (lf 819750797209681966) (lf 14698504331) (lf 14698504331)) (node (lf 16577880275) (lf 1062958370959122502) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973581) (lf 107214061027363) (lf 972885277557686328) (lf 1140973581)) (node (lf 3154485265) (lf 774702705234247704) (lf 3154485265) (lf 3154485265)) (node (lf 103367511432038939215052822) (lf 117655261151318) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056315) (lf 8559955857719852957704) (lf 2056315) (lf 2056315))) (node (node (lf 119307280490633) (lf 107213658783784) (lf 9003002007648207601732) (lf 119307280490633)) (node (lf 66524816023577) (lf 9297933718055750565916) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095537184) (lf 1062972117002059788) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 8560036924712169029644) (lf 2105567) (lf 2105567))) (node (node (lf 86441664369572614215221262) (lf 981902379597906006) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 864783494948585512) (lf 1581247) (lf 1581247)) (node (lf 15638257833) (lf 1044940128856637490) (lf 15638257833) (lf 15638257833)) (node (lf 3260711) (lf 882786895388934164) (lf 3260711) (lf 3260711)))) (node (node (node (lf 92919001325703) (lf 3162467) (lf 1098971775351849002) (lf 92919001325703)) (node (lf 102816082665643) (lf 963875879145439248) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906611341) (lf 1135002771931398190) (lf 15906611341) (lf 15906611341)) (node (lf 139104933028069) (lf 1004421478253002834) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161240211) (lf 105557411520528) (lf 1098997064119550008) (lf 14161240211)) (node (lf 7583637521) (lf 9297978751853001097240) (lf 7583637521) (lf 7583637521)) (node (lf 6510288921) (lf 860285394489851912) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 846751500763332616) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 864785690951942188) (lf 8117540285406610391122) (lf 12550643867)) (node (lf 138001394393267) (lf 9150449837458353291292) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 891817739512496148) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 1098955282677432332) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830105) (lf 756688302966505488) (lf 2214830105) (lf 2214830105)) (node (lf 614467) (lf 6862972516317008347180) (lf 614467) (lf 614467)) (node (lf 16846250155) (lf 129757338239032) (lf 16846250155) (lf 16846250155)) (node (lf 3424567) (lf 9002857866071852417044) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 9003001981259928535060) (lf 1204359)) (node (lf 1417349) (lf 1116978477548142608) (lf 1417349) (lf 1417349)) (node (lf 1630405) (lf 9150422824656682041388) (lf 1630405) (lf 1630405)) (node (lf 1135037413930598572) (lf 909834883244310596) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 882803388063350834) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 6198808653873847435288) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241853523) (lf 981886980865081402) (lf 6241853523) (lf 6241853523)) (node (lf 16577781943) (lf 1062970465587028060) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 107212585041944) (lf 8117513251714218213436) (lf 5838675991)) (node (lf 16443138197) (lf 9150566928849641881624) (lf 16443138197) (lf 16443138197)) (node (lf 8191345281055680184474) (lf 1062972116733624328) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 8707745983091911983112) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 121506572230805) (lf 107214061568046) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570745373) (lf 774711501327269928) (lf 68723570745373) (lf 68723570745373)) (node (lf 2007269) (lf 860290894061338662) (lf 2007269) (lf 2007269)) (node (lf 3178761) (lf 9002956940865608237068) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3293515) (lf 1062940778772758566) (lf 1155205)) (node (lf 127005338427527) (lf 864785690750451728) (lf 127005338427527) (lf 127005338427527)) (node (lf 1777801) (lf 9298122878036193493036) (lf 1777801) (lf 1777801)) (node (lf 8657969257) (lf 1099000917779185732) (lf 8657969257) (lf 8657969257))) (node (node (lf 774704907278172292) (lf 3441021) (lf 9003001997752602951730) (lf 774704907278172292)) (node (lf 3154468879) (lf 7895963151853741735960) (lf 3154468879) (lf 3154468879)) (node (lf 7852499013) (lf 1135012667535917120) (lf 7852499013) (lf 7852499013)) (node (lf 136905775554777) (lf 7231754255613330292744) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 31337759285257) (lf 774711497837576227) (lf 8117477227315245695044) (lf 31337759285257)) (node (lf 1107989974220161190) (lf 9150341751067296202780) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853149) (lf 909832137485139980) (lf 14832853149) (lf 14832853149)) (node (lf 9335178535360133824700) (lf 6936642381429482881036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8117414157133615939724) (lf 107214866874426) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557073053) (lf 819747498674798632) (lf 106115557073053) (lf 106115557073053)) (node (lf 1908841) (lf 1004410480452206634) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 9002758786880050085908) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3342681) (lf 8707908129171172032550) (lf 11208417415)) (node (lf 7046766601) (lf 1135002771930857488) (lf 7046766601) (lf 7046766601)) (node (lf 1941707) (lf 864786792409727022) (lf 1941707) (lf 1941707)) (node (lf 16309182643) (lf 1099000917913403462) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 13087014947) (lf 1098986069003108408) (lf 1204243)) (node (lf 7583686697) (lf 6715398552731947221016) (lf 7583686697) (lf 7583686697)) (node (lf 8191327264458147414166) (lf 1117012562409160794) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615675) (lf 6936723444023752441864) (lf 8389615675) (lf 8389615675))) (node (node (lf 972861642219094152) (lf 1116999921246863400) (lf 8117513257211776352326) (lf 972861642219094152)) (node (lf 11511308769138242289688) (lf 7084369465202851627036) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 876645) (lf 1004393986301149204) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 7969759128750899150860) (lf 2056415) (lf 2056415))) (node (node (lf 1564833) (lf 1117010368419266646) (lf 1564833) (lf 1564833)) (node (lf 1581121) (lf 92366493564968) (lf 1581121) (lf 1581121)) (node (lf 16712016041) (lf 107764957872184) (lf 16712016041) (lf 16712016041)) (node (lf 3309867) (lf 972858889278521364) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10268778629) (lf 3309923) (lf 8560136020396645777450) (lf 10268778629)) (node (lf 129205167038635) (lf 1116998268757737488) (lf 129205167038635) (lf 129205167038635)) (node (lf 12322848423038629232654) (lf 8043645207327418089526) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1135043461982863588) (lf 1044957723190165586) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944596496403) (lf 117660831105040) (lf 1062977062656868408) (lf 15944596496403)) (node (lf 11289920813158002606098) (lf 9150422813661565763608) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16711885015) (lf 882780300131205128) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 945830694041878536) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550627467) (lf 981891932693938220) (lf 8560280157574954451026) (lf 12550627467)) (node (lf 138001260044443) (lf 981870487116922908) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 1004413777510744084) (lf 1925315) (lf 1925315)) (node (lf 8657969217) (lf 7969840193544191967244) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214797329) (lf 837753097467133968) (lf 2214797329) (lf 2214797329)) (node (lf 1663171) (lf 783720900679024684) (lf 1663171) (lf 1663171)) (node (lf 68727060930667) (lf 1004410481660166204) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211577) (lf 8560172037099036901396) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 9002920916466635718676) (lf 155653)) (node (lf 6510092321) (lf 83570400100368) (lf 6510092321) (lf 6510092321)) (node (lf 1613957) (lf 819749695416352812) (lf 1613957) (lf 1613957)) (node (lf 13429734148749317144620) (lf 1004421476776607804) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 2885787659) (lf 3260777) (lf 7969885246033140170794) (lf 2885787659)) (node (lf 837765199746654346) (lf 117655261069328) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5839151123) (lf 100062001217590) (lf 5839151123) (lf 5839151123)) (node (lf 8121147447) (lf 990910671653404760) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 138551552344080) (lf 7969876248729490063420) (lf 10268876947)) (node (lf 12550824083) (lf 864774698855563288) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 909801897895477256) (lf 1794139) (lf 1794139)) (node (lf 68727329366077) (lf 1098953083654176776) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944730714125) (lf 1116987273641295907) (lf 9003002018643323879512) (lf 15944730714125)) (node (lf 9224227823600260169882) (lf 1134992876326617116) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 990873288258060308) (lf 7852597349) (lf 7852597349)) (node (lf 141304157634752) (lf 7305793435686459179020) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 873778601320824964) (lf 3342661) (lf 7969759143044550311974) (lf 873778601320824964)) (node (lf 88858040197222780681601030) (lf 864783491727163408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630345) (lf 864785692898099244) (lf 1630345) (lf 1630345)) (node (lf 7449960527) (lf 990899682979577924) (lf 7449960527) (lf 7449960527))) (node (node (lf 80999653353768227677749252) (lf 3375481) (lf 7969840214434912895026) (lf 80999653353768227677749252)) (node (lf 12684992683) (lf 8043483061248158040088) (lf 12684992683) (lf 12684992683)) (node (lf 7852499027) (lf 1116994970223247418) (lf 7852499027) (lf 7852499027)) (node (lf 66528306077785) (lf 1062977062656868447) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10268893319) (lf 878296495806578716) (lf 8707836083671761879100) (lf 10268893319)) (node (lf 134153036513428) (lf 1116976278525575192) (lf 134153036513428) (lf 134153036513428)) (node (lf 6510321755) (lf 860278797688422412) (lf 6510321755) (lf 6510321755)) (node (lf 141304224653533) (lf 8560235080896750436360) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121506840682645) (lf 107214598160438) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557187741) (lf 6862972514117985091624) (lf 106115557187741) (lf 106115557187741)) (node (lf 6912794663) (lf 972882534013272102) (lf 6912794663) (lf 6912794663)) (node (lf 3326217) (lf 8560280119092047478796) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 7748515307749944885286) (lf 1006706695)) (node (lf 1035927981128999046) (lf 94565516541968) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 58829979639883) (lf 1116987273641721900) (lf 58829979639883) (lf 58829979639883)) (node (lf 7852679219) (lf 1004421477447696454) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 3408255) (lf 990895278289027128) (lf 5301739535)) (node (lf 855780147877691534) (lf 6420241640352802766872) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262711205908) (lf 119853210615886) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 141303956185305) (lf 9002641686692668473352) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 84628054252200188107210772) (lf 878304193193394216) (lf 8707809066472044118084) (lf 84628054252200188107210772)) (node (lf 35737953558553) (lf 7084324429206577840156) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 990868890211549196) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 8117234002149041668108) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 107215269527616) (lf 778273) (lf 778273)) (node (lf 16980091037) (lf 837761897184313384) (lf 16980091037) (lf 16980091037)) (node (lf 108807751488355205487820840) (lf 122607492333618) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522845) (lf 8560054943508725055508) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 9002812842170206535722) (lf 13745036271621)) (node (lf 15637749897) (lf 1116992771199516688) (lf 15637749897) (lf 15637749897)) (node (lf 1941701) (lf 9150548926545760272430) (lf 1941701) (lf 1941701)) (node (lf 68727597867109) (lf 1044946177043005514) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570453523) (lf 107213658325008) (lf 1044946171204288568) (lf 5570453523)) (node (lf 3020234769) (lf 9150368770466037219352) (lf 3020234769) (lf 3020234769)) (node (lf 6510288983) (lf 1135043453861691504) (lf 6510288983) (lf 6510288983)) (node (lf 16980599027) (lf 765686707202113544) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378251) (lf 783720897659125804) (lf 9003002008747719229510) (lf 1946378251)) (node (lf 67624059232299) (lf 837755299040804892) (lf 67624059232299) (lf 67624059232299)) (node (lf 942147) (lf 122605479067668) (lf 942147) (lf 942147)) (node (lf 1958111) (lf 846753699786588172) (lf 1958111) (lf 1958111))) (node (node (lf 1826971) (lf 13087146080) (lf 1826971) (lf 1826971)) (node (lf 140750441922748) (lf 92366493712424) (lf 140750441922748) (lf 140750441922748)) (node (lf 8255266891) (lf 118760074313784) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 7231970434992514236436) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3326269) (lf 8707809040083765051412) (lf 155655)) (node (lf 105563922071704) (lf 774704900767711248) (lf 105563922071704) (lf 105563922071704)) (node (lf 12027664488512300269574) (lf 819749697698054188) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980484331) (lf 1044957721713770556) (lf 16980484331) (lf 16980484331))) (node (node (lf 9597722763) (lf 3195245) (lf 9002956957358282653738) (lf 9597722763)) (node (lf 1053944579064422538) (lf 1135026961187029008) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953375891) (lf 1116992771199991862) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 1062968272133914712) (lf 16712130803) (lf 16712130803))) (node (node (lf 10268876933) (lf 878297595049787416) (lf 9002893916859104002108) (lf 10268876933)) (node (lf 133603213598867) (lf 83570400542744) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626072629275) (lf 990866691188293640) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 7969840191345168711688) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 878301994572759086) (lf 8707908158857985982556) (lf 51131384569869)) (node (lf 68723839311931) (lf 6420241649148895789096) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 1044957719029415956) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 8560172032700990390284) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 8560090982201348735014) (lf 1409392645)) (node (lf 100617059377319) (lf 92365419511824) (lf 100617059377319) (lf 100617059377319)) (node (lf 1777861) (lf 94564443078700) (lf 1777861) (lf 1777861)) (node (lf 16040943791) (lf 1044942872669577284) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887652997286160605188) (lf 3506553) (lf 7969876243231931924530) (lf 9887652997286160605188)) (node (lf 130304812884139) (lf 9297861658262689251352) (lf 130304812884139) (lf 130304812884139)) (node (lf 7852417045) (lf 963875879816708160) (lf 7852417045) (lf 7852417045)) (node (lf 66527500640313) (lf 1099005867393450088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429642899) (lf 107212853329948) (lf 9003002003250161090620) (lf 14429642899)) (node (lf 65424767508531) (lf 6420223628153316507676) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241869853) (lf 846753702135431180) (lf 6241869853) (lf 6241869853)) (node (lf 139104664527037) (lf 8707836055084459556872) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 107214598438966) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091067) (lf 9150368779262130241576) (lf 16980091067) (lf 16980091067)) (node (lf 15638257831) (lf 1044926379995160614) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 9003056020057410568204) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 7969885243834116915238) (lf 4765048839)) (node (lf 2751782921) (lf 837765192095219728) (lf 2751782921) (lf 2751782921)) (node (lf 12175328513094792527882) (lf 9298276000423524368428) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846332147) (lf 1044943972181205062) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 3539327) (lf 891820483057057848) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 774702704026288152) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426915254343) (lf 981902372954128470) (lf 65426915254343) (lf 65426915254343)) (node (lf 1121531563521933528) (lf 7231790284410349322248) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 119307280507029) (lf 107213658636328) (lf 8707836088069808390212) (lf 119307280507029)) (node (lf 66524279136281) (lf 774704904257503260) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1044957718492545036) (lf 1827031) (lf 1827031)) (node (lf 2105595) (lf 747674507715854348) (lf 2105595) (lf 2105595))) (node (node (lf 188431) (lf 13087014990) (lf 188431) (lf 188431)) (node (lf 516155) (lf 7896071247040891846696) (lf 516155) (lf 516155)) (node (lf 13282196226605860028456) (lf 1004418177570586674) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522847) (lf 8560090972305744085012) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061028098481635332) (lf 3490145) (lf 990885382684344362) (lf 9740061028098481635332)) (node (lf 58827026571307) (lf 102262098051088) (lf 58827026571307) (lf 58827026571307)) (node (lf 1941645) (lf 1116988373153349678) (lf 1941645) (lf 1941645)) (node (lf 139104933028083) (lf 1062972121162809418) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161191059) (lf 107214061027344) (lf 990910671452045368) (lf 14161191059)) (node (lf 7583670289) (lf 819738701508034584) (lf 7583670289) (lf 7583670289)) (node (lf 53332287348761) (lf 666607518017028104) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846315739) (lf 801715504221143048) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 878301994438541356) (lf 8560262138778398425162) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 8043645193033766928412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 882810540257738772) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 990868890009927692) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826959) (lf 138551552344176) (lf 1826959) (lf 1826959)) (node (lf 1597507) (lf 1134999473396514856) (lf 1597507) (lf 1597507)) (node (lf 15906726091) (lf 127558314950712) (lf 15906726091) (lf 15906726091)) (node (lf 3309875) (lf 8117414150532183326740) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 8707836061681529323540) (lf 1204357)) (node (lf 1417385) (lf 864776894657298448) (lf 1417385) (lf 1417385)) (node (lf 15503909063) (lf 7896044227642150830124) (lf 15503909063) (lf 15503909063)) (node (lf 139104127590573) (lf 891820484734795844) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 3342701) (lf 9003001993354556440618) (lf 11476787339)) (node (lf 7315234859) (lf 136347495825424) (lf 7315234859) (lf 7315234859)) (node (lf 1089988771729391762) (lf 864793390553235514) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 1099000919121363032) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677910035) (lf 107212584894488) (lf 8117477222917199183932) (lf 1677910035)) (node (lf 16443220147) (lf 9150548914451132366872) (lf 16443220147) (lf 16443220147)) (node (lf 138003542139091) (lf 1044957718224109576) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 9002857859474782650376) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663780156267462668) (lf 963877534318641198) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738221912093) (lf 774711500119310376) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 860280998456541222) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 9002902897670079692812) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000343173) (lf 3195211) (lf 909818389160460326) (lf 10000343173)) (node (lf 127005875314855) (lf 783720896249823248) (lf 127005875314855) (lf 127005875314855)) (node (lf 14564237449) (lf 963864884700430380) (lf 14564237449) (lf 14564237449)) (node (lf 7584211053) (lf 1062972120760156228) (lf 7584211053) (lf 7584211053))) (node (node (lf 95118293049477) (lf 3375485) (lf 9002956961756329164850) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 6862945483724127797272) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7852466245) (lf 9298140903429819285568) (lf 7852466245) (lf 7852466245)) (node (lf 113643749955258445145505848) (lf 6272523563778688778248) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7896026202252887867526) (lf 107212853608476) (lf 7969885260326791331908) (lf 7896026202252887867526)) (node (lf 93696104730989123407757334) (lf 8043537106642709839900) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 891817738975625228) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131196) (lf 9003074032256896827400) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6936696433977169445004) (lf 963877535123947578) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559213) (lf 819747496393097256) (lf 12953559213) (lf 12953559213)) (node (lf 16577781927) (lf 1099000915765919782) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 7231871355800711905300) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355786375) (lf 3490135) (lf 8560262118987189125158) (lf 13355786375)) (node (lf 57727112241161) (lf 95663954444304) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173196812426) (lf 7084387489496965791790) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 1062972120894373958) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973577) (lf 107214597963811) (lf 990899676335603768) (lf 1140973577)) (node (lf 7583686701) (lf 774702706307989528) (lf 7583686701) (lf 7583686701)) (node (lf 119311441748167) (lf 1117010363385905238) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615731) (lf 8707529810309797806088) (lf 8389615731) (lf 8389615731))) (node (node (lf 720660063086346376) (lf 92366493253667) (lf 8707908145663846449220) (lf 720660063086346376)) (node (lf 66524279021593) (lf 7084333436405832597532) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450695200) (lf 1098955282677751820) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 765688906225369100) (lf 2105535) (lf 2105535))) (node (node (lf 1319067) (lf 117660831187030) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 9150449844055423057960) (lf 1564859) (lf 1564859)) (node (lf 16712016101) (lf 1044957721042681906) (lf 16712016101) (lf 16712016101)) (node (lf 3309863) (lf 891794094777892884) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10268778631) (lf 3195235) (lf 7748479281151949111338) (lf 10268778631)) (node (lf 96218878664843) (lf 981890277923356688) (lf 96218878664843) (lf 96218878664843)) (node (lf 1062970471896088716) (lf 7084387493895012302902) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980582645) (lf 990907373118521426) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161436819) (lf 105557613084688) (lf 1044956066809086008) (lf 14161436819)) (node (lf 7583834129) (lf 7084387477402337886232) (lf 7583834129) (lf 7583834129)) (node (lf 8120901657) (lf 105012487716872) (lf 8120901657) (lf 8120901657)) (node (lf 16846119099) (lf 882780298319167496) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 878307491996762156) (lf 8560262143176444936274) (lf 14698127515)) (node (lf 103916399583387) (lf 9298023790048298139676) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990887) (lf 891794096455729172) (lf 1990887) (lf 1990887)) (node (lf 8658034785) (lf 7231970430594467725324) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 774702701744422928) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 7084333445201925619756) (lf 680003) (lf 680003)) (node (lf 15772246187) (lf 134155384815672) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 7748515297854340235284) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 8707908119275567382548) (lf 1597575)) (node (lf 1876141) (lf 774711497837576208) (lf 1876141) (lf 1876141)) (node (lf 14564253893) (lf 9297996777246626889772) (lf 14564253893) (lf 14564253893)) (node (lf 1957999) (lf 1004413780731969604) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 3457393) (lf 945853783786061874) (lf 1155085)) (node (lf 4094009357) (lf 6346382606463792283672) (lf 4094009357) (lf 4094009357)) (node (lf 5973368901) (lf 9150566947541339553850) (lf 5973368901) (lf 5973368901)) (node (lf 16577650871) (lf 1062972122370768988) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838659603) (lf 107212585173016) (lf 8560235109484052758588) (lf 5838659603)) (node (lf 1548437) (lf 9298140881439586730008) (lf 1548437) (lf 1548437)) (node (lf 9224371956933029675162) (lf 1098983321566609416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 9002893888271801679880) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386186381) (lf 1116999921649516590) (lf 103914386186381) (lf 103914386186381)) (node (lf 11658900736126696767532) (lf 774711502401011752) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1876165) (lf 882810541465698342) (lf 1876165) (lf 1876165)) (node (lf 3211529) (lf 8117540246923703418892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3342667) (lf 1098969576328593446) (lf 1220741)) (node (lf 127005875298439) (lf 94563234840592) (lf 127005875298439) (lf 127005875298439)) (node (lf 1908873) (lf 981879283209945132) (lf 1908873) (lf 1908873)) (node (lf 13577380161132323242088) (lf 909835989198389318) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3506557) (lf 882808885621522488) (lf 1171471)) (node (lf 91277957943849737030778894) (lf 756688306724732952) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241689621) (lf 1116998268758130752) (lf 6241689621) (lf 6241689621)) (node (lf 136905775456473) (lf 7969624018563054534664) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48929945329673) (lf 774711499381112872) (lf 8707773037675025088580) (lf 48929945329673)) (node (lf 1107989974220161174) (lf 9297915703657241051164) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 139103053766813) (lf 909804096918732812) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872510601273245884) (lf 7231790286609372577804) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 8117414155484147122316) (lf 1135014320964337722) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139101174472877) (lf 9150404808059149271080) (lf 139101174472877) (lf 139101174472877)) (node (lf 66528037642343) (lf 891817740988891178) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490073) (lf 765693304271880212) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13356032135) (lf 3359067) (lf 9003056034351061729318) (lf 13356032135)) (node (lf 57728185999369) (lf 837769590141796368) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663117) (lf 864786793483468846) (lf 1663117) (lf 1663117)) (node (lf 9224480056519836713138) (lf 945866978798223434) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 13087146019) (lf 972886377069330488) (lf 1543675923)) (node (lf 4362461201) (lf 7084333434206809341976) (lf 4362461201) (lf 4362461201)) (node (lf 9076798002144061571222) (lf 1135026961187078234) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255332443) (lf 7969741112153366380552) (lf 8255332443) (lf 8255332443))) (node (node (lf 972865490711134344) (lf 1134999473395925027) (lf 9002956972751445442630) (lf 972865490711134344)) (node (lf 1531963) (lf 819740901605031964) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 860280997248581652) (lf 942181) (lf 942181)) (node (lf 2056383) (lf 8560054939110678544396) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 1135024766928781398) (lf 1826977) (lf 1826977)) (node (lf 4362575929) (lf 963862685677174824) (lf 4362575929) (lf 4362575929)) (node (lf 1117020816129425576) (lf 107758515421240) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3326251) (lf 990873288056438804) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11342520453) (lf 3342691) (lf 8707709972986590625834) (lf 11342520453)) (node (lf 102816082649227) (lf 1135012667535654928) (lf 102816082649227) (lf 102816082649227)) (node (lf 12322920488879339945998) (lf 864791190456238134) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2023543) (lf 1062964968028889170) (lf 2023543) (lf 2023543))) (node (node (lf 15944596496389) (lf 119859854393360) (lf 1099005860212703288) (lf 15944596496389)) (node (lf 11289920815357025861650) (lf 9297996766251510611992) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14564384921) (lf 1004410478170505224) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084797) (lf 972852292208754696) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 14698111115) (lf 107213927219244) (lf 9003002015344788996178) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 981870488190664732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 945837291984273428) (lf 1990851) (lf 1990851)) (node (lf 8657838145) (lf 8117414146134136815628) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346521) (lf 864774695634010128) (lf 4362346521) (lf 4362346521)) (node (lf 1728707) (lf 9150368781461153497132) (lf 1728707) (lf 1728707)) (node (lf 68727060930661) (lf 891817742196850748) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277113) (lf 8707745989688981749780) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 7969939277134040809492) (lf 286725)) (node (lf 10805813401) (lf 1116976278524854288) (lf 10805813401) (lf 10805813401)) (node (lf 1630279) (lf 7896026213243641315372) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 990895278490615868) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5033271307) (lf 3309929) (lf 8707755008982864412714) (lf 5033271307)) (node (lf 1053944579064430763) (lf 1117010363385823248) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7718264915) (lf 963870383332311094) (lf 7718264915) (lf 7718264915)) (node (lf 7986896951) (lf 1004423677678944344) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537312403) (lf 878287699444989976) (lf 8117450201319434911804) (lf 10537312403)) (node (lf 16308986035) (lf 9150449835259330035736) (lf 16308986035) (lf 16308986035)) (node (lf 51133398278219) (lf 1004418174752014344) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 7231970428395444469768) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 1116987273641484332) (lf 8707908156658962727000) (lf 33537050976269)) (node (lf 1548349) (lf 1116978477548830748) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1004423673115541524) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 7748515293456293724172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3162439) (lf 8560054953404329705510) (lf 872488965)) (node (lf 88859811120685952419553314) (lf 92364211552272) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15638143175) (lf 864785693971841068) (lf 15638143175) (lf 15638143175)) (node (lf 7449927759) (lf 990899676537126980) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 3408249) (lf 8117414167024857743410) (lf 9887652990688889487364)) (node (lf 11611234445) (lf 702645111196188696) (lf 11611234445) (lf 11611234445)) (node (lf 6241804309) (lf 1135009369001164858) (lf 6241804309) (lf 6241804309)) (node (lf 66528306077753) (lf 1062977070374420584) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282175639) (lf 878297595318222876) (lf 9002983988851651575868) (lf 12282175639)) (node (lf 1499191) (lf 1134990677303492632) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 1004393985764278284) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224653501) (lf 9002956938666584981512) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 103914654638221) (lf 963877534855512118) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472891) (lf 7084333443002902364200) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040927463) (lf 1004421475300212774) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 8707854071681992327180) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 7969876236634862157862) (lf 1543577607)) (node (lf 1035927981531652230) (lf 1116987273641295888) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50033081278475) (lf 1135001672419639340) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332403) (lf 990900776048754758) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154239499) (lf 3441023) (lf 1044938474622779448) (lf 3154239499)) (node (lf 1071961176664260774) (lf 6715389545532692463640) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308438262711091220) (lf 7516979278) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 9445854497302812360920) (lf 6124985639985762959368) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84628054252200188107210760) (lf 864783491727163427) (lf 9002956971651933814852) (lf 84628054252200188107210760)) (node (lf 66524816023607) (lf 774704903049543708) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 1004423672578670604) (lf 778327) (lf 778327)) (node (lf 1007711) (lf 8559955859918876213260) (lf 1007711) (lf 1007711))) (node (node (lf 221207) (lf 1116999922857476160) (lf 221207) (lf 221207)) (node (lf 139100905906333) (lf 9150422822457658785832) (lf 139100905906333) (lf 139100905906333)) (node (lf 13282160193960349040680) (lf 882810542271004722) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359007) (lf 9002776801278559600660) (lf 3359007) (lf 3359007)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 846770192461004842) (lf 22541666230281)) (node (lf 127554691580040) (lf 1135007169977434128) (lf 127554691580040) (lf 127554691580040)) (node (lf 1613965) (lf 981880383795314734) (lf 1613965) (lf 1613965)) (node (lf 8389599349) (lf 1044946171204460618) (lf 8389599349) (lf 8389599349))) (node (node (lf 10134659219) (lf 94560953065488) (lf 972892974139195448) (lf 10134659219)) (node (lf 7583670313) (lf 9297942723055982067736) (lf 7583670313) (lf 7583670313)) (node (lf 8120901719) (lf 860264503768612872) (lf 8120901719) (lf 8120901719)) (node (lf 16980599019) (lf 6936741458422261956616) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 878297596391964716) (lf 9003074066341757288518) (lf 3959660571)) (node (lf 32439015923739) (lf 837755300114546716) (lf 32439015923739) (lf 32439015923739)) (node (lf 942115) (lf 860290892853379092) (lf 942115) (lf 942115)) (node (lf 9445859000902036996286) (lf 882782497342423052) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 136352529055840) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151776) (lf 1116985074618466344) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7181262891) (lf 122610042732600) (lf 7181262891) (lf 7181262891)) (node (lf 3195187) (lf 7305757411287486660628) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 9002956945263654748180) (lf 77978150488493595035746308)) (node (lf 319523) (lf 783712100156669968) (lf 319523) (lf 319523)) (node (lf 12027736546106338197510) (lf 9150404810258172526636) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127639725) (lf 1062972120223285308) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403029131) (lf 3244397) (lf 8560262121186212380714) (lf 10403029131)) (node (lf 1417261) (lf 7516979216) (lf 1417261) (lf 1417261)) (node (lf 133605361344659) (lf 1135007169977909302) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130791) (lf 1062968266563772504) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537312389) (lf 878301993096364056) (lf 8560181066288524214332) (lf 10537312389)) (node (lf 1089973376620322962) (lf 8043744270026546003992) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 104575551798932480008470554) (lf 1004423672310235144) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658288700) (lf 8117414143935113560072) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127537679366701088780) (lf 878304193596047406) (lf 9003056064037875679324) (lf 85837127537679366701088780)) (node (lf 33539064438813) (lf 6715389554328785485864) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906709733) (lf 1062930883168428052) (lf 15906709733) (lf 15906709733)) (node (lf 3252619) (lf 8707745985290935238668) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 846767993437749286) (lf 4630618117)) (node (lf 96218610196615) (lf 92366493253648) (lf 96218610196615) (lf 96218610196615)) (node (lf 1908933) (lf 94565516820524) (lf 1908933) (lf 1908933)) (node (lf 16040911023) (lf 1044957722250641476) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049483) (lf 3187075) (lf 8707746006181656166450) (lf 95118293049483)) (node (lf 12684992653) (lf 6346436649659320827928) (lf 12684992653) (lf 12684992653)) (node (lf 6241853509) (lf 963875880890449984) (lf 6241853509) (lf 6241853509)) (node (lf 113643749955258445950943320) (lf 1099008059235991647) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 963877533110681628) (lf 8707908141265799938108) (lf 12282159239)) (node (lf 31339772698647) (lf 6715371533333206204444) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605853) (lf 882810539720867852) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 9002983960264349253640) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 121506572181645) (lf 1116999922186387510) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399599773) (lf 9297942731852075089960) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911047) (lf 1062954526560845862) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 9003074034455920082956) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9002902911963730853926) (lf 9597689991)) (node (lf 7046766631) (lf 864786790262095888) (lf 7046766631) (lf 7046766631)) (node (lf 12175328519691862294538) (lf 7084369475098456277038) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662547) (lf 1044957722384859206) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222791) (lf 13086515216) (lf 909834881834975288) (lf 11745222791)) (node (lf 3154485289) (lf 7895981166252251250712) (lf 3154485289) (lf 3154485289)) (node (lf 103367511432038939215151174) (lf 9150566962934502342742) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315186392) (lf 7748299118475156291592) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 88520954912905) (lf 963877533915988008) (lf 9002983993249698086980) (lf 88520954912905)) (node (lf 35737953443865) (lf 774704905331245084) (lf 35737953443865) (lf 35737953443865)) (node (lf 12987084341976450695256) (lf 1062954524816015372) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105591) (lf 6936723446222775697420) (lf 2105591) (lf 2105591))) (node (node (lf 516119) (lf 13087146062) (lf 516119) (lf 516119)) (node (lf 516151) (lf 8043645199630836695080) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 1004421476105519154) (lf 16712016103) (lf 16712016103)) (node (lf 3162407) (lf 9002812830075578630164) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061028098951421958) (lf 3514795) (lf 1044928579018096682) (lf 9740061028098951421958)) (node (lf 90068884478223274941366282) (lf 1116994970222805008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906611397) (lf 1135002771931267118) (lf 15906611397) (lf 15906611397)) (node (lf 16712114419) (lf 1098989367538212938) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161207443) (lf 107214597963792) (lf 1044953867785797688) (lf 14161207443)) (node (lf 4362412049) (lf 819738702581776408) (lf 4362412049) (lf 4362412049)) (node (lf 66526426882073) (lf 860278797419986952) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846315707) (lf 6936777487219280986120) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 878304193461829676) (lf 9003002010946742485066) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 864776896805077020) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 882786897200971796) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 1044912086343680012) (lf 8658067553) (lf 8658067553))) (node (node (lf 8191210140627507527822) (lf 1135043458626453624) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 565315) (lf 9298275998224501112872) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 129755190755384) (lf 15906726059) (lf 15906726059)) (node (lf 3326259) (lf 8560136008302017871892) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 9002983966861419020308) (lf 1597573)) (node (lf 1384581) (lf 85768349646864) (lf 1384581) (lf 1384581)) (node (lf 14430036103) (lf 837764095133827116) (lf 14430036103) (lf 14430036103)) (node (lf 15906676909) (lf 1004411581708681284) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476885643) (lf 3285391) (lf 8707908131370195288106) (lf 11476885643)) (node (lf 33538124898317) (lf 138546787516432) (lf 33538124898317) (lf 33538124898317)) (node (lf 1089990970752647314) (lf 9150449853951027707962) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 1044956066809110620) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677910023) (lf 963877532842246168) (lf 8560199080687033729084) (lf 1677910023)) (node (lf 1466517) (lf 981868288093667352) (lf 1466517) (lf 1466517)) (node (lf 121510733439131) (lf 1062954524547579912) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245805) (lf 7748515291257270468616) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736230924) (lf 981891932828155950) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311917) (lf 7895981175048344272936) (lf 68723839311917) (lf 68723839311917)) (node (lf 1941733) (lf 860285396503117862) (lf 1941733) (lf 1941733)) (node (lf 3318163) (lf 7969939272735994298380) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 3244363) (lf 972868784883171366) (lf 1122437)) (node (lf 100617059360903) (lf 819749693805658128) (lf 100617059360903) (lf 100617059360903)) (node (lf 15637979273) (lf 963864885774172204) (lf 15637979273) (lf 15637979273)) (node (lf 7584211049) (lf 1098986074036666436) (lf 7584211049) (lf 7584211049))) (node (node (lf 10537246853) (lf 3391869) (lf 8560262125584258891826) (lf 10537246853)) (node (lf 1433647) (lf 7084306412609045069848) (lf 1433647) (lf 1433647)) (node (lf 5973254165) (lf 105560633245760) (lf 5973254165) (lf 5973254165)) (node (lf 113643749955257345633878072) (lf 630578718380752904) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 8117459212916736180292) (lf 1253401)) (node (lf 93696104730988573316399126) (lf 756690505747988508) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8389369885) (lf 891789698409218060) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513900345000124) (lf 6272559594774731063308) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8117288054694580748428) (lf 981891933633462330) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953559197) (lf 7896026211044618059816) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 882810541734133802) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 7748380189865518874644) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3227993) (lf 8707836071577133973542) (lf 11208351879)) (node (lf 3825541129) (lf 95665028186128) (lf 3825541129) (lf 3825541129)) (node (lf 1663173) (lf 837765194645454894) (lf 1663173) (lf 1663173)) (node (lf 16846315731) (lf 1098987173548294214) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140957193) (lf 107214866432035) (lf 1044942872669356088) (lf 1140957193)) (node (lf 4362461225) (lf 9150359763266782461976) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415315) (lf 1135024762163822678) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615723) (lf 9002677715489687502856) (lf 8389615723) (lf 8389615723))) (node (node (lf 7969714099905612644488) (lf 92366493474856) (lf 9003056050843736145988) (lf 7969714099905612644488)) (node (lf 11511056563710617518104) (lf 783712103512260636) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12987084341976450662432) (lf 1099000914021089292) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056439) (lf 6936741460621285212172) (lf 2056439) (lf 2056439))) (node (node (lf 1319063) (lf 117655261069347) (lf 1319063) (lf 1319063)) (node (lf 1564855) (lf 9298023796645367906344) (lf 1564855) (lf 1564855)) (node (lf 136904835899561) (lf 1062972119552196658) (lf 136904835899561) (lf 136904835899561)) (node (lf 3162411) (lf 909808493555810324) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11342520455) (lf 3228003) (lf 7969840210036866383914) (lf 11342520455)) (node (lf 129204361732267) (lf 105559559241744) (lf 129204361732267) (lf 129204361732267)) (node (lf 61028197556295) (lf 837769593765707830) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712114405) (lf 1004423677276291154) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 107215269134352) (lf 1062970465587003448) (lf 7748434236364146507923)) (node (lf 11216124835161132335144) (lf 8043618169236979400728) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 66526963769369) (lf 860290892048072712) (lf 66526963769369) (lf 66526963769369)) (node (lf 9298289549712696230074) (lf 891787497708126216) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 107213927071788) (lf 8707836095766389784658) (lf 12550627475)) (node (lf 138001394393259) (lf 85768350056476) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892547) (lf 1004411578487455764) (lf 1892547) (lf 1892547)) (node (lf 8658034753) (lf 7305757406889440149516) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346525) (lf 783709901133381648) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 8043564137036567134252) (lf 1614019) (lf 1614019)) (node (lf 9224444023324234301610) (lf 882810542942093372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522871) (lf 7969876226739257507860) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204363) (lf 3195205) (lf 9003056024455457079316) (lf 1204363)) (node (lf 125355869667460) (lf 783718697226534928) (lf 125355869667460) (lf 125355869667460)) (node (lf 13356277897) (lf 864785691690139692) (lf 13356277897) (lf 13356277897)) (node (lf 7584211047) (lf 1004418178778546244) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559947) (lf 3482023) (lf 972875381952938034) (lf 15944059559947)) (node (lf 7315365933) (lf 6420169582758764707864) (lf 7315365933) (lf 7315365933)) (node (lf 7852466259) (lf 9298140900131284402234) (lf 7852466259) (lf 7852466259)) (node (lf 9150697582724241866934) (lf 1099000919389798492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659591) (lf 1116999920173121560) (lf 9002956967253887303740) (lf 5838659591)) (node (lf 2007229) (lf 83570400690200) (lf 2007229) (lf 2007229)) (node (lf 9224371956933029609626) (lf 1098953083654496264) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067180221) (lf 8707754990291166740488) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230797) (lf 1135014320159031342) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658900736126696652828) (lf 9150359772062875484200) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1892455) (lf 1004410480183771174) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 8560262104693537964044) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 7969840207837843128358) (lf 13221666949)) (node (lf 819750800968704134) (lf 963864884028997648) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15638143113) (lf 9150566939844758159404) (lf 15638143113) (lf 15638143113)) (node (lf 1990771) (lf 909835982755938374) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 3539325) (lf 891816085010481208) (lf 1140973579)) (node (lf 96218744414351) (lf 756688307798474776) (lf 96218744414351) (lf 96218744414351)) (node (lf 7852498965) (lf 1135012667536048192) (lf 7852498965) (lf 7852498965)) (node (lf 141303956283625) (lf 8117197971152999383048) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 48932092846101) (lf 878296496611885096) (lf 7969939303522319876164) (lf 48932092846101)) (node (lf 1107989974220062870) (lf 6420241642551826022428) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353181) (lf 1004418175020449804) (lf 16980353181) (lf 16980353181)) (node (lf 1056891) (lf 7305577262904345001996) (lf 1056891) (lf 1056891))) (node (node (lf 8117414157133615890572) (lf 107215269396544) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 9297978760649094119464) (lf 139101174472861) (lf 139101174472861)) (node (lf 66528037642341) (lf 1004418177033715754) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375389) (lf 6936741465019331723284) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 7231925411090868355114) (lf 7305658333200028598407)) (node (lf 11342766217) (lf 864791188308672528) (lf 11342766217) (lf 11342766217)) (node (lf 14832722117) (lf 9150449847353957941294) (lf 14832722117) (lf 14832722117)) (node (lf 2007157) (lf 1004418179181199434) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 107212584452112) (lf 1044943972181000248) (lf 1812111379)) (node (lf 7583834159) (lf 7895990173451506008088) (lf 7583834159) (lf 7583834159)) (node (lf 9076798002144061472918) (lf 1135026961187209306) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8255266907) (lf 8560036922513145774088) (lf 8255266907) (lf 8255266907))) (node (node (lf 972865490711117960) (lf 1134999473396146216) (lf 8560262136579375169606) (lf 972865490711117960)) (node (lf 33539064487979) (lf 9150404801462079504412) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 1004396185324437524) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 8707628891700623392780) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 119859854442586) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 963862686750916648) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925227) (lf 122608700391480) (lf 1925227) (lf 1925227)) (node (lf 3359023) (lf 1044916484390191124) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11342651529) (lf 3178857) (lf 9002857878166480322602) (lf 11342651529)) (node (lf 129205167055019) (lf 6443089936) (lf 129205167055019) (lf 129205167055019)) (node (lf 12322920488879339913230) (lf 864791191529979958) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147507) (lf 1062972121699680338) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946361877) (lf 13087014928) (lf 1099008059235991608) (lf 1946361877)) (node (lf 12550856883) (lf 7896071238244798824472) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043033) (lf 891817738707189768) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727732019261) (lf 990866690986672136) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698373275) (lf 94565516541987) (lf 8707908153360427843666) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 9298140883638609985564) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1089999768121016514) (lf 1004418175557320724) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17249050873) (lf 8560136003903971360780) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830169) (lf 963853888912556048) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 9297942734051098345516) (lf 1613893) (lf 1613893)) (node (lf 68727060930605) (lf 1004418178241675324) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309881) (lf 9002893894868871446548) (lf 3309881) (lf 3309881)))))))
set_option maxRecDepth 524288 in
private def p36260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa547c04f5f853e0a447af507d853a41f291ec5870b9148ee06b9239943e289416f8a2ea46f0b1c91ac62f0c5a15fa919c419088148c69188141027a3ce2918cf6b02763d0a917cee51f7a04f4835522d8eae1d343674ee19dc2093c799522b8eda1c3a914c12909b9489e0ea81df02ad48961ea864d0ca20dfa138c211011609c2411c8631045488e0ea81df02b91ede40787b68083010410f52219e463cc42548f18a43f15cc2ba86f6a35316dc8d4521d89e2154a90dc7810e710efe1df878107d148663b883dea42f150c3bc8554a42b0fbc2c58400900316244005213a13e1dfc3b3521187f2153420c520f811609ba3f2c8af0fc9057e16d82f1149d056e0ad81d702bd483607a849886670f3c199520b8056100403492098f12207a901c593043d4806015840080b30fe402c8418861700948d6830b067947fe2c991f7854e47d601d821e8fbf230c3ef51eb8a8615540c791e990ce1f0645c87c0a3c3082c8eec12902b9427e37386e50afd0fae1e9878307d5223e1e983ea90db205c419c86f10d906fe370816d06d906f60de81d5037d1e762b492030c111e3e2d2804d08211e26458879c800b00142c990ee8da301742204005800a3bf42ce90d310661e2487183f30b02165c878840110421e3c44785e10b3643cc31c86010c0a1c0c15090ed08d63daa366c6d10e9e1b32419c02b23e91e263c4845721a51e262cd90f3098212ec2548fdb21da439c07691dc8acf1c0c30440058fae166c8799201000a159622c90e28ac7209c40e4005800a15947b5809120d6166c87987890ac620cc2cb859b21e61e24322909f0ac643c414a858123d115962cd90f30f12191484f85670aca158c2b0859723c243c28f4c6090e0a47da8f0c02f23fe0c4415190c2a3bb15c42b784a923d11e268f580050b3643cc2c0859d21a60fbc8ee881d0f1221cc8f090e3013241ac10885e30ad21684903c42521b947761f78401005e3dac04791dca3c31784002859d21a60fbc2cd90f30b0221cc21290dd0b4215a4419821123c241ac8618705012218241518f6aa3c3084c188909e90670fbc041801f0ae215bc44587891066113c28284a923c148162b49203911622bc43951bb8c7218123ebc43121a51f3e2f08604800b00142b88037004a1674869859b21e613047ed84a901da439a0cec7050c0d01561038158800b06742cb90f1000a430c2ce90d300620c747ed400580a640dc12785810b3643cc0218053206e015486e85a100360674901906b0532178c38280050f1246ea002c2990bc6000c107856f0f9e1f5c3f2822b04e20014193835d061e427a901c19d00a2013c0088de51bce1674869802f00623dac7ed82a7017606640d081ee833b014402780110b3643cc2b68de51bce1674869819d20d6480c7b582a7051648140f781732395481600880bb034213047ed520380a640dc2ce90d30b2e43c402a90dd0b420fc4150859721e2083c2cd90f323fe17848718459240312ec87651ff8b02100440e878910e6165c878856923fa1914382909f23ef0c44861419d80a640dc2ce90d30b2e43c402a90dd041e16841f880430b3643cc2c085e3033a0a3c8fb828f0bc6083c15790c30e0a18e412782b90c0608a43f4888a833b1674869859721e2178c02a90dd07e2166c8798581033a430c14c870523fb100430491fb904247e6451888e833b014c81b859d21a6165c87885e300aa437410783f10b020a540ce91f79ed60214200881d0f121f5c15c826e833b014402780111bca379c8fb81ef033a02ea8fbc1a7017547d62ce90d2a3e70ae483551f18b4247be31c85c6a3cb47943eb51ed8d3a04cc19e51eb8b2e43c28f4d0e70a26125a8f3c83323cb22bc40e51e381ae3bf28f0c49721cd477e2338f6aa3bb0fbc2608fdb003e004c6f28de7080212ec017802b21da3dac77e81af011a04448edc14f029607ba8ecc69d026613728ebc1f903a6154c3e388c310c91ed644b87b4a3ab02ac8e9c833115e1e9a35cc6b90d7e1d9a8e8c7bd10de22b28e7c1d903ae0b2c3af833ea39b0f3c08c8685066a1ad43f888c31149472e04880ba8d7b1af436287668c17016c12246078c16156c30351c98bc218228e3cfd1063e3f8a8e2c6f306fd470e07480e703dd1cf61ec82c88e771cec3a6873c91030a64440482f90c620ba8dad1b50fad47064578832904f1e2441347eb800e00042d18228800b001c00287eaa37f209c457887ea37b22bc3eb4881800e000c2f1826e90031c1430447998f3220023c6c78d11011fae1af864505f91e4e3c987ea90531e3441447d18fa222c43f351bb911618223cbc7970fb546e630491b7906646d6457888aa36722c43e8483b8b2616742cb9154858b0f6416247978f2e20ea8d8c7730d611fa645787ce8fb31fa445187d88f63227c3d851af825a04c401251ad825e04ac01251ab824a048c01243e987a60fa28d4c05d0489469e40188c3116941f6150829320f92c5627984f109ca2c528d2d1a5093612bc86851a5a1a6128c87351a39eda035c77f51a183ae077c0dd519f840e049c0ae519d803a15dc123519983b207840dd4991a332271447b82e1132146668cc899b05ba24028cdc2df05ea29328ccc2df05ea23b28cbc2df05ea296266dc12702b5333e66784f109ce3332667ccdb09ca333a8cac49d095e40228c9c20507bd) (ReplayFast.packedGroup 6 0x475e1fd92328fbb08443ee430b87ae0c2a8e7c54323ad47361f791fc83871a0c0e1519389e24a32667d291199d2bc61ec9236956707e48f548cd87de482a465cfb7250123262a29274918f1dd490e48c5869a47322b3c5890acd230e1ea92c491730b8c95948b78a8a4a62458c3d9252922be943927691570f6492b48a395662bc20afc2f302bd227e1e5921890df0fbc90048638bce483a430c1db239d09be108826e8aab150c2aa440b87e2102a208c3f108210cd61e783348457083c1154227841e089a114c20f045108961078224889b0fcc2264337879e0cda15ec3d105790bf610982fc90370f2c8c943df87960f7a200c3ef080110361f8840c881f0fc4207441387e2104a244c3f50911143e2a2850e88fb152423e47c990361f2240cc81b1031202640d88088fef206c3fb41d390de074a3e1c86f0f8521164378844901f21bc43047bd90de1ef2406c80f10191f8e40787e28f5f203c3d747a5901e1e923f7c80f0fdd003e431800e8f5b218c3d6489d913e2272421c89f10852136455884c90a722ac42948a1917222da42fc8b910bd212e45c884a900b22e44024879918621e23cac8c30f292176461885c909f230c427483f918620fa401c8c310051fc646187f0912f225c4504859912e21623fec8970ff91b8e45186e2906f228c41b47ab91461eaa3fdc8b10ff521ce45788728f0f22bc3c3474b91921d2a460c8cd0e9522ce462874a90fb232c3a5487b918e1d2a43cc8c10e951b8e45986e28ad321e42b4487790ee15a243ac8750ad121ce43985688f9b21f42b447cb90f615a20e9c7cb03a51f263e681d28f8f1f240e947958f8e074a007c795001d1e463c8800e8f171e2c00747878f0e003a1b8c3cd06e10dae1e6836a86db0f341b6436f879a0dba288c5450a21133e2a384ce89a3151c26844d38a8e134a23dc54908f511e62a4847888ff152423f444b87e6112a227c3f3089d11261f984488aa7150c2a9454f8a86153a2a8c5430aa1465625b9194a56b081495a52af84be4aba955c26125554a5e1ea92969903097c64052298a9a48a2926c3d5249949a61fe9268a42f080c90b42718bce09c2906c65b241906fe1e681be8f1f0fc43c751c587aa4712163c3d9058d0b361ec82cc8a33152c28c445587f6115219dc3d706750cfe1eb833e86830f5c1a0449187fa12421c2c3d507090dfe1ea837e86fb0f541be449987fa1262249c3fd092513862a684e089bf153426f44dd8a9a137219cc3d706710cf61eb833c88330fe420c449787fa125a26cc54d09b1136e2a684da87cb0f4c1f243e387a60f8a290c54b0a4114762a5851c8a37152c28d451f8a96147a95fc3f9257d4ac627e92b0a4e7165c939525b87fa496a1dfc209077d47662a691d8a3db0f5c8f652cd828a4b2e43487bb91561eea164c23f048a16c416452c9a35209142d68440a58f0b14067808090ab21bc42a47f391561fca962c27306f9412e0b981b49f6b3ed482552c384120fa2960c20b07d116d62da85ad0d911b4602986d0a57f01742db8418a57b033c0668024a577005c2b8821ea57315dc00e8242a56f0f5c349812706794ad62a1877d0aa54ace17282e714f141163be84f30a6603fc94491e925513ede7db849f097212d47fa4fb79f6e12b42548ff69f6f401c260913e892b0ff424a4fb59f6a3edc26090449f6b12b42548fb4a56304a493e52af806e4974956c56b043d4aae2d6920300220912954c1f707164a9e0b38190a54b12b48a052a3898212b48a141c38eea151c94c848310ba217c46188b910ca214490e81c309a14a863ba84f10a664a2494fc1f9253b21c40c887c590361f1294dd29b143a0bac517529b85d20bd45ce529982da1b842418510a52f1bac1bf529584fe0dfa2abc5430aad4a4e27884e717b94a4627a84f109ce2c42947c3d7024e0ce2946c5430eea4874357928b90d222a645588a8a513150c0fc85330aa52ace944928b156e0d1c559528b86a60d345d9528986aa0d2c1a88aeaa50f4a1c484835312954a1e1aa835112254a0e657848319653afe9418ebf031606347594ebf9da2061c75f52858b5a1772941cecb1d72062478740418b3a0102940cfff229e12848a35251a036454c255917c977b1d3c3ab8732892b196c24a4af1977a2bc25b4d25116e62da41c48b50a4ff05c405781b4a4fb153434c841509bd412e7dd90530956412a93dcd931d0612ac71d511f9fe6447c255910c892b03d424a527987162bea93bc95b138e0d3c48f527582d2120c2875251a4a230a41c58c1aa4e700ec159821ea4e315dc00e824487030f541c0526f83aa077c0aa4c81806e014c04047dd8bc602142b4826f10fa203c3ee4bbd99020d3c1a28bbc99032f541a48c80a4db07740f5815495e32bc45608343160d49ae92a820703be06e2667cb15199e120c66a526981da125a933c017003a0202932d25924b9498e01a811124c3006c040525f8a9a140a92ec0530489496e2a5854d092149662da85b10ecd495e139837e85f7084c17d5255840e0552929c2e118bd49461c78395192d493e1fe80ed092949363758380a4970ff424a52498b42012c2e4806d248f221c3d1c8630f4549162d6824087cf0f4c10583b907cd0e0e1ea8382a4870f543758382a48305cc0dd523f8bea026414542cb87b20b2a7afc3d304120f8a7abcf5f1eae)) (q (ReplayFast.packedGroup 6 0x78c1e993ef1ab206d40c383dd16894fbe6d9875d1a4a0a5c6cc87550ec600f49f78dab0d921a9c64b53ef8eba349414b8d9907a6480c1328cef07ba035c51d4c9787aa0f4c5b4930b02162b5a14bc2a3052e325a985c3d707a636be6148345181d325e6d78d9516ab0f541ec930a8ebb36645aa82af1b36087410a91f71b2a49cc1ea83d907a60f743ae83191b2e0d7c62a8bc105b229a23aecd9b07ba36bc3ae875507b20f4c6d987350e0a31845eb82d914f92d5610a81e903b6349464b8d591b322d546cd831f1b664f84677815501ae04ec12b89f2a7c312e426093e11b492d566cc8d591a4a076c0f183d907a60e1c0c383dd036a2ccc5aa82db16e1325e18e8d9b062e365c6cc8323042a0f543aa83d70ec60f4c1ee93ef27e24fd41548d9506be31d41a4834b15ea4fcc64b53f59b3636646d9875d0eaa0f5c3b183d31b5e1cd43828c8306920d2c5848cc127e7054c36553f1863a366c18b8d97064636cc10a875d07aa1d541e98bc106be36541548daf0e6a1c145eb53ef9a4a0f4c67780d704ae28929f6c58323754fae99680aaa7d3021405553e781220a129f2c5a1009610429f1c5a124794f8621a8d9ca7bf10cc6ce53dd87ae0f64029823ea79313bc9e4537f879a1b6c43c481183b207849bf46598fe2204232ac6590ca94f6e36d8710a6bb009495e935ca653032c9945383840603149c18556a7b3082c1f153d783fe4f560a287bb10d2155a9e9c17f0dea14729b9c76f26e51ec60b386db06d906163b785270aa903660fa886510d61e543d8818501b14f461dd83e8a79f1a2c0908334a61f0e6c135930ea79b0e6c1c98c18a79714d40c953c982361a0c26853c78c7a22743a552f38a6a0e4c979474990d221ac454889d0d6a1d2431e47f78fee21c29e2d1ad004a0c0419e53c3860a0e029e0c1f902d214a496ed2dd0aa54e7e1a6939ea3fb1b6c0b391fca77f30349dec34d02321a1419a53bba77643ec3549190a7771a9435690fea773062c0c68f42a76f149c29a8b4aa76b48fc290809702f20a2c2bd8024a7670f3436d862110f14ec62ff8714a75f04cc270530783fe4c1a9d6c52715594eae0ff8146a7531a0c35853a78232046c603539f82324e7a9d2c16f03694e8e07980ef03dd4e865e28bed261e2ce29cfc77503fe13dc9834c9b8db61b6464d539d82e60eac0da539b8db214ac915539987aa05cc0f7445182ea114428f53978ef217fc36c85270e214e56182924ca6db02dc08781bc902704849b64805900a204a9a5d34b08014e4e2f78288a4870ecc92153918a7e1ce29c7c17324994e36067823705954e2e01980baa51b150c276811b251a155a9c4c04904554e1e2f9828aa70b1b643885363a6c606429c1c47d2703210c435537f817206d29bac53103fe4dd29bec13309bd4dee09484dea6f30bcc9bbc2ed173d4dd627993738aa64a5438752eb8ede4baa9b8d2bd05954dbe1fe83fb0a354db63458332a6d7114c0be851ea6d304843459256993b1b6c36c8c9ca6cf223c3a7875126a14d963e28192a6c71f0c40352f382ce1b6c9798192a6c3019c0a4535f807202ea9aec2750e794d6e1e688030f2a0db4089935985f20cf29abc1690a214c4e11682c7058a1d7c989535581ae065a9a9c63525314d4611682cb2627079c19f43a387464c4a9a7c0a70f5e20929a6c82508011f6e00787daa69717249a4c78d103d4d1e03082210b76099a9a2c4f325694d0e8938feb09824412027c04f01014d0694a8552829307e427980ff02924a2299fc85310d14cf642f8866a6771f0c40b5313a62a09cc1f481d503b24c4a99cc75925e91e4642788650aad045e0298024822b045c08a82fb0f261e42986c16726194cde0b7817100494c361c9930ca66b04640a3533382ea06ea921c17324854cc62ab8149a5960522997c74f0eae1ce2996c7af11294cae34a8766a65318ac23e46558caa1d9a993c75105954c9640b93239066155a990c27325ea0784921531f82ce0e2c0c9531d83ea4c6498dc3930c514c6629a876f0aa94c5e3c092c0a62b09cc3a687510706078497a5313a5ea4c463ac8382a61f059c986c6db06dd4c2e2f78286a613228440941038212040c01252e184d60dba0e4c0bd03924b82983c5572596051a94cc7792532485a982c78d11194c0e16282cb0c5a0a2a980c1e702a94bfe8d6833ea5fb032c23f52fb8dea148297cc68b0242134a314c6db02ce0f3429a876f03f2150c432886710061f04450836f06da06440c987110e1e47ac04285e30c8a0384302888b237a1f94439826f05f61a243148878a5ef049c19e52d78c424b5a186c6ef02ee0c341c252f584e61cf2979c7110f8b1f1445f52f183b2079c0ab52ef824e0cfa976c05304854bae94c8554a5d31f040cb52e782ea147a972c62108f94b7e0fc92dea5c703fc0c852e186de09a439e52dfa42e4b768f48192a5b721b42aa52d980320a2a96bc0c508f94b560b38192a5a71df41a7881aa5a305a436c84830a214b3e36c8510a58b079c0ae52b38aa64a6638892959142219a3e5c40110461f2a946c79510c94a1e104888e809f013c02881eea503003c3e552778b1e177293ac20b111d495e0e9887ca46f0064040521d8b1e4a1290cc76f241f14d42a9520b859618bc2ee5201a39602ec06682c4a3fb0dbc404c80910e147ae38785890e21) (q (ReplayFast.packedGroup 6 0x1e2403541db852e501c12481db1ab2178c2f087550c7207a23aacd2927e634ea0f4c297280e0a8467580d719f2115c68141db852e36cc7188e511a2e353c2d0804b01ae01ac3cd8827082213246f78e5703d21d540ed8763085a05743678e8d0d5a2a1a6accd591b13160c14b86390c0a0a3c14a82a11b1234a26e1c639054218126dec5a11b6f160c8f74d59852e501c1248db3112622343d6878d1b6e35642c186390542369414b8db319fe36f406b93f3014e021c71e4db78b0647c469a4da58b42171a6acc8930f5a222c8de8085053609bc05383d30c720b7410a8c2699ef171c982860499eb078c67a87ed08ca36da67ac3d503c6395c67a84651c5533d62328297280e395c67c8d5d1a5e035c14988870f5a4fe2675c21514890f560f183d507b20a5c1eb82410ae608fc00c828d19d636dc2338cf387aa0f6414b83d7048215cc11f8019051a395c6e18cf327ba33d467b8cf099d733ac6ac829719e60f641eb83d5048215cc11f8019051a4f7472b8cf519ee119467c4cf787b20f4c12d923b08ca34ba67ac1db03d21d541eb876307a60ad418f831d02aa1b244518d2b19ea035c67b4d59852e33cc9f893dd05660abc6ac846719f135666ac84671b8d35661ea84671c6237dc12d863906be2f1267bc3d907a6096c91c4ceb9cae38ac67584671a9133ae72b829727ba3444679828f07b20f5c11f804301ae4fe43d487891bd601aa0f1c297280e0ffc72b829703c633ac68893f708022074412881f237a1ebc3c68e0b0b8e18e468b87ed08b611b46788d0319ce179c0458293014e0b841374ceb9b4a096c6d2829707fe395c0f1886f104247e440f878d104a1ebc3d28db319ee35646758dbc9ab30a5c6d993f30fda362471e8e51051e17848dd4ceb9cae0a5c6d983d707b235642e3859f0482091c0218de100da08546754d59852e36cc31c8e5108b611b471e8d350116035c14980a699ef369414b83ff1cae078c437881f0f1a20943d2804b0b424f8ca00806b0b8e04dc17082f51ab233da6d2c29707fe395c0f1886f104247e441287a5103a46f46d98e4b1b4a370c02582111bd601ac06b8d4908da11747518e650bc60a544318ea985c218126f5ce5704ae37aa705c25919e92b7617082f515b933de70582971b6633da705c29707fe395c0f1846d1bd636cc7054e57852e0f5c1ec8261248937f6327924a9b3b0d1451b4d738e120e7a6b3cdb727e638626b0d1e5080135766d98e130b42376c12481e30b92171c3538639280a38c2675c7550ec604ec6b983230d92395c353831d26160a446fe4c5f87aa1d543b183d300965004035813b18be1b2418c83231ac2357418f8ceb1acd317e09b83d707a6317c9858d1d869a0d4c6014c5f87b20f4c17482d31ab2317a67bcde11a56012c9fe4cf387ae0f6411f80111d51325e6c4940719e20f541e98cf5192e0c64679831f19ee33ae1ee8d9c992f501c67a87550ec61b2468e93ff1b12501c67884c119d60c7467b8291192d3aa61eb83d9255a0902705cdef23e237826e9c011043d36966d98e4b280e3444025802b07b20f4c9f98e650fda3a8c2f08401104a20843d291f91b120a3c15386051a92057c9fe4d8987aa0f5c1ec855d850e369414241e383c638ac2c58ea30aba370c3f6c2a916a915760f18e2b0b1a3aa46d98e4b280e3444015855d1bd634440f483d503b60f5c1e98319063e0c8c6e98e0b1b1205541af813b01c22bd457482fd06861fb43d1940083c7501c0f483d503b6078c1eb83d90b06161c2c28e311c6e33e4a02823f04820c8c9f89273003215cc18f8d6d02aa371c69781b5051a376c6fb813b030e36dc1af8aa0a80b501c67c8e3703d2076c1e98ddb042a2d546db831f06465012a03c25f27b950166fb8d6d02aa0f74148813b1595500e8e881448a27144c2485401809601b29ffcd1d0d4e33d29fec0d700d54fc61ea83d707b208fc120801b27e14fee025813b00d94fe604280a6a7ef36cc1eb83d90b3e1684123805319fd4fd6411886ea7e70f541ec85f501320a32991d3230fe94fc62ba830e950713bc27b8a82950f2a1c50384ed15214f86414878aa7bf27e41a389fc9b670f5c1ec8dab8b6e01741234da58ae600641234da1828201b26cdc5a10815366604585e7089d365e04380aa9b2b1fd43de81449ab30f5c1ec83d3189e0d3456e4d258c9e19ea677c0f50cb60c3a3aec7d905f9107665e834d18fd0a5e1ea83d30eba0a5c01d841d1b2a349490182651b3233bc6ac8317063a365c6cd8d9d86be0a446094d999a4a36641ee93df1b3534966cc8d251b3a0c7c1ee8d9a9b3b34946d58d990eaa1d8c6d986c90d4e1d741ec8d9d05a20ba452c4d9d97fa0b745234d258eba0f641e98d2517ea28ec1708c269a4b36ac3ae8297083a36546cc87550ec60f641e982911b360c7c6d986c90d4e29ec1698c5e99df03e43ae8297083a36546cc81e907aa076c1ec83d319de055409d8af515ba09ac565441d87aa0f649f34297852e10749ef8daa883b349414b831d1ab200b418f8db31b321d742c286a7097213046d28d9d008209249f0841d19de36849f7c13b24914f7e18e8d59063e36cc25c84c127be369214bcd251b321d741ea81db03c60f5c1e98d9b052e4fbc1918d59036a061c5a08b43168a0d1c1c68b690cea2d4a9f7c75d1a4a366c14b8d9903b6) (ReplayFast.packedGroup 6 0x3a643638e2f1b6e12f46c644558ada0a2a0d8caf708aa39a43638e2f0bc22c3c2a5846b1a9a021c0178b170a82060c6e38d8d1b6e06c473d8e0d09060a8c8ea844e962f1b1c717846b1a9a2c5c3978b1d9d5a13042548cd11b192c5e37c86c71c5e1154734808715ee162c2f085f9161e1d6c3a98e0d0e6a0a8c6b686091cf62c5c44546c788c61b1c73d8b1d1d5a129474c46c79b6e1b1c0f581dd086210b40ab4b1d9b7a2c746eac42d1d152c763638b0f03d6077427184cb1c9e107c0ae4af79d4e2bdc58e8e9908ca38bc6b68ccf894639ea58ecb1d199e371c6c64ccf8e561b1c2a58de095ef3a9c7568af71d32333c6db8e7b08de12a47174ccf9d5a36342608b1d88de38ba57bcea708ca3ab425d8e2e88ab15342a58af71cf62c7422a801f09252c7657b8e7b0af2496a57bcaf708ba353257bc6c715ee36340858b1c98d30b7c6344b1d95ee363422d8ea708b23a646678b0f0a962c74384818d09062dfa667caf71b1a116c22c875b0ea6376a5bcc58b23992c8e2a580990bea115258ec31d1c192bde2558dee8f67006405d46c78f661b1c73447b388b22bda363cb0f0d8e39ec3d98e2f1646353457b8b1d08d23a9a58ec087005e162c2f08401103a2c5e8e08483089d1ece2318af68d8f1b1c5918d4c8d8f152c92d85790a9a124c00f84551cd20fcc2ba801b2422393c6db8d8d0c9e3ab424a8dd50426036c57b8b1d0df215040c186c71d1600b404381010f661e1c02584c116f23452363c6c71b7a2c3c2418b16964711ac57b4b178a96139458b46c789c61d4c3b08b230d8e36346678cd19b6e39ea58ecaf7163a36342318dc71c5d333645486b4963b2c3c2a58db71cf633342418b1c999b36dc73d8ccf0cea3332667c54d0a96140c6678e8a999b36dc73d87530a9a1d8475686c90a06127c7454b239d5a12e47454b1ba6121c32580c54d0a96357257bce990eb61d4c3b0854b15ee1b245808737078a2c8c6668b1b0a522aaa666cded0ea61d8457b86c91d5a1aa492f8e8a9647152c553852d162d2c4619e833f060608d42bf4b019d322c4474c854b19992bde74c854b15ee2c04552caa516462c5c29a8b1c964714a42978b229603153433a867124b6140c5808e7a95ef3a643ad87530a9a07740f28cd11c1a0fa40dc831b1b6e0e0473d8af70cea140c580c49b1d152bde2a58b1116022bdc1c68b1c99a3152c1e28b11199b2c5c2988b1c962314942958b22961f15342a58deb1d322c3c5888ccd19a236dc73d8507094639a46f7c4571c5d33460f581dd1b1a056493684bd16f310d47174b119d321d6c3a9854d0a9614c4292853319a22de4588846708da38bc39c8dc7035a3632588c54d1d3214942a5853316f207740f2810b036d2c3e2a6854b161e14945884deb88c638bc6e38d8d1b6e39ec24e8e8b1bd611ac6a6854d087627fc06b8d149bd7118c7178dc71b1a36dc73d84a91d5a152c22c846b08d239a46a68ea70bc200bc2c5810b0a821be43978e0d054647326f0c10b0a81376e191873299a315342a5852519a1371e26084ab1d5a36f66b68e7a8f3f1eac3cf4d899b7a0c8c6c48d43096a355a6decd891a8612dc6914db78a9a152c6b34db38d92497a6c4c7530ec236246918db324be0c8c3644db39b12348c2a6854b064604146ab8493095234fa6c4c4c10956355c69f8d6d8c9e496a6b3c0ed092535761fe920c98bf171c62f806a9a73207c3c688250f4a168402585c705da01aa693cd39257e349a6acc76f0e29353e37a817f070535261cc839315e9191e32386db05f934ee2a185310cce231c94586b09a6b0eb49264aa5954a4eb45534d2fa692171a543c25b23dd2a0e5418a869a5701341144d178dd21462688c087014d33fe0ba8520889b021c2264cf98b42012c207444d8bc2113267ac5a3271133ce2d085c88f1746cc3c54cf18eae1d3c675c6790e69339e34e93ae9947021c2f091b90899327e13c817b06f9325e09e806c98bf0b8411447ef8bc618223f6cc9f194614a45b547cd85fa1fbc3e6475587323072300c56d052f15e433d41e98bc618120f1c0d7014d076e72b829703b618040f18d49280e009c68841e3852e501c0ed860103c60a5c6d981e9004e34d42d08d2b04ba36dc44191f91b12178c2f0875483d30a5c0ed86010fda339c6d98cff07fe078c70586391b7a220c8fc8d890bc617840f48cf28c03078c0ed8e57052e317c300802b0b1634449fb8c97051e0a9c6788e0b0c72178c67b4c979cae325c14b460199ea117414b8db319d618042338e1299d7119c70c460183c617842d08c5f03b6119c2358cf91c4a00a46b6858304b618e42e3888323f2180438183231c6d317ea03829683c7078c0ed43d590fe171a0f1c297280e078c1ea84650fdb1fb401580271a5d1fb667c802f19cd0f566a780271a2d078e2338297280e395c0f1802b1a22345c1598c9683c711b471841db9cae0a5c6d981e307aa09240ed8ceb280e119c67c8e131c5635747188ddb110e0acc3f687a318bd33ae0ed83d503c633d467585e30bc2119c6b34ceb852e395c2c1863919d634ec302888d0f1a119c6ae4d3b87b20f4c694c2d305d23172675c3d907a629e452b82d119d533d672b84671c55076e1ea824903c6395c14b8db319ea501c0ed8e2b1c9634447518d490096035c15084571cca021c681c0a70f52)))) (q (q (ReplayFast.packedGroup 6 0x2bde07c81eb0a9a1d842a584c1096e49ec6da8e9507fa483492d8d03067a15d457b4d279a9a348c07c8cc10eca07ac0f287611ada387c6d18587006212dc2cd8e731a4e378c07c8d0724da354a6a6cd2301f2330425584a7095a12846cf8e3b1c52388c6a68d570b0611a471a4d5799fa00a407c926d1bbe354e92f825d02761a849244d4d8b3612043b281eb03ca1d84693c03700a6097c18c821f067a03dc938935d047d348e231842d1a4635b46938e9f09723a1a693c4bf09663a52691cd230966129c7394d239cee12847434d1b80524fea681c7530a9a1d8493686c90a05337e6b684b3094e10b47394cc18b760fcc6608cdf1a0533061f98cc1085a371a68ac54d0a963452681c54d1bd5330625c84a1198131a60d6935e9457097c12247ab8b42168c3d58dc7145616842d18c6919bf13042558cc19b7a35b466047ab8b42168c66f8dbd1ada1eac660849d1bd9337e2dd84b907e51eae2d085a30b7635b466084a10936001c6a684710f5533062a68da3257e3902634c5bb07e52bde12f925c945710b46f647ed81f20fca3d5c54d1a4d1e763f4879a8c871e9441843f38c8611ac1f9464387e6001c69183231aae36dc69f84a908c634ca243c8270f1d0fce3ad875307e6121c6ed848707e6190c191879d1d623a7c3848e108f3b1e7438187071c1d1e7674e8705063a3822321c48707e6001c0d8875b0ea607740f2879d0f56190c6a38e9d055e0a9c31c83e91c1237041c18cbf194e0f741af8dc48f571d940f6875303ba152c66f86391aa60abc15383e90e7a31a465a46438f5618e46a9845d1b6e190a3cec75303621d8419186c903ba1d4c447879d0c723ac46f986a7189a0bac660479d8f3a152c66f87ab8a4a338a3cece9d1d3e37a431c86a719c9190e73685071cfd121e6c383f31b22190c6c987030eb61d4c39984871b2206c43a981dd0c72312c54b82e9111e32fa321c1b107e636442c18d871ab61d6c3a981dd03ca152c18c831f1ac60e040dc8d6b0e72084c3848d6d0fda35fc1af83f50c92357c5918d7b0bc20a7c3ce44879b0e0fcc6c880071a4606c43b2875b03da1d4c0ee82af054e35ac39c873d07d21c2431c8cbf18e60b7454b43f3800e11b46c484651a65002607286490f99001e003845b000e06c424380090c862c8c6af858308be35c401783f28c8700240038d870c86364c25d87aa8c8700240038d870c861eae22b8d708c8735b42518d7e8013121c003845900110fce20085e3053602140178e0c87df4d2491e400988ae2c8c0048dc11b7636dc2518dbe80130a6c10884570362160c5918db70c861eac1f78e1f07ea0fcc445800887df06c422b8db70c861eac2c18a2b07de0c8c74186491bb11eae71281b087df00bc1f785e30536084443b879d0f5614dc9f446438c8612ec6c646438bc60a6c10885831c3e37b471483f50e06190c3ce4a2b86463a7a243c0071b2236dc73f848708be3a7419184a51d61121e6c88e351b6e39fc19184a91d610fce2f188730c92190c6e5831b1c75002671a8dbb0bc646ea003caf71b520fcc23481b1005e36dc681800708c6387a003c4630b0600bc0048003000e38746f685e1054246ec44591c110e6121c22743f39b5236dc1f98e130cbe386473f8e2b1456127c7484d0388c638d2515ce6d010e36dc73f81b11a0610ec2a6854b1a36096c06b8a29090628aa681c2491b66346c06b8db11a0536ce3a9876102a636ca715c29d1c1f0c747074e1988d22bda709caf71b520fcc2348e129c230c747084e1386463ac21f9cda915ee06c47098db71c32275c31c83f293af0c8c74143f38bc2021c1f985830a960a848dd888b112647043d6844f0156060c2a086f90b061534241848713ae1e74712c5a30b420c8c6de4e19864639c2709caf71b5236dc1508e131cbe118c2548e1c9c2706c42c18db71c26118c2f0808707e606c42c1854d0802387c6f686430c7246ec44591c110e6113c24189d69c2717840438e0d8a96209441087af23f202ac30481831c171be42a04de18b46012412a82289b63153402580491caa4afc6d84dc38bde0a2a6d4caf71af6118c6b8802f0362161c200882123f211a46c885e11b852bde57b8da91b0e364c6bbcde1097635c26adc54d0b4616846ad92bf1aed37866c9842d0962360a6d4caf71b5237842168db71c16126c2588e829c173a542528e729bef37dc35386a51bcd37de74a86ad1be937866d48af71bc236dc6fb84bb1d0537de6d48af7094637826ecc3171bb137be009828a9b8b0c5c6e24ded8a9a168c2d08deb9b3e4afc70b4de19c7636dc2528e1e9bab4afc2204dc78a9a369c95f8e449b7b15346da92bf1cb536a657b8da89a1f10c46874da99d3e36dc73b809d1b5211d4216849f1d0d36a66d484651c5136a66db8d8d895239da6a6c54d0b4616846d492bf1c912bde1918af6999f00bc05587af26992c762f7861a95ef35b46c38d7f0946126c6b8842d1b050ab639682ad0c3506c60d88e8b15ee38bc2318e99163a35b424d8e7a95ef2c746e38cce836306c46f68d4d15ee36326a6c3231639333e1918d8c963b2c746678e2e9a2b124c92d801b0aea4842667cead199e363425c8dd499a320dc2264ccf9d5a36dc73d849f1ba92c5e3ba8553161f4a2c35a4af7827610ec68a46c790a61f1a0d8c6c71c5e06c474c8ccf0362) (ReplayFast.packedGroup 6 0xc741888e31067a4a6c95692d193ea0bcc55752ad869a0d545c7529ba1fa435c2608fdea5330864753528d81220b1293dc1d9034e472c162527195960bd44fa4e31a6f2291a31dc63b0c7208647185265844208b49df4e318b26166c3af87510d9231245ce825904b629143a882ef184e223c621820b04121dd456a8b4f09ee03fc718483b89ee496a31dc1170c7620ea745c35106aa309c93a8ad49077164c2cd919110760c74260901c90472e3c5cf834d155d18ee08b863b1d1608643ac87650ea21d7c5ce88230622384c97b8c809d173a2c12c825b1e0521b695a886d1035496e3be932510354756923806a8c77045c2c9859b0b3a475410c863aa477012c75052399e06035c7b852118d4e462a906cc2923e30bd4523463b8ebe1d4436487010c7618745cf8ea7143a4eec4478b9b03e2155c4338b9511424e0c22184750a4647961c383a107722e449ed8ba0a3ab164c2cd875f0ea21b24380863b0432027475383a107720edc4478b9117422cac5cd81f125e5473652391c985c22ff2371c6e310ed3b865ff82e11491396e00f80ba9ac7358c17082df1475358e5fa82f514691c0617985c1148d1bf612d8ee0822f045c37e8701052a0a7c150875107ca15b43ac875f0b36164c39a86c9218e3dfc83d8d8901220a241609041049647248e682191cb60d1c5dd82ff1ac5473610c8bd2a3930f9417582ed0bfe29f2380c1170e021bf2587cb0f0aad3a8e099822d067d1fae11692ee8e031d441f287590ebe166c2c987350d921c046138c4b18921fac1ee870521f91fae2c990c706a23a2a380cea30ea2166c2c9870107ca1c1487e83dd04321faa380c3e50e023a8e10c8e3c8e03166c2c9859d0ade17ec38082191d451c068988703225211ac7bf8459222e021c884802f0e0234443d391c1089e14142549269223946ee1798a0ca3731a1435a4eb190d21a1466640ad9c8230aa054c0ad000602a2750c02b1d413ab617482e517a53a9e7518a3b05e22872751c2f305ea2e4a750c06b241221ba74cd28b0aad3a1e0b983809cbf4b641624e3d97420bcc52447eb9d0e309a380d131221213047f746fd822e1fac2cd8593043243ec1ee875107ca1d6439a86fd0522425c727905b049638f472f46fda1f60f743af87510d9246447508ea50c3a309c6158c290e021bf435193c6913718f435a88a9113539ee73d8c269d2321ac44e863c9d0f2e4c1798a3a8fd7164c89741178b36045c743859d043216ec3af87510d920a5414f863907ca1fac12c8bd317d60d1c1a986a717762afc83f81271c9e0cfa3f5c295053e0a8431c856d0b0242f47b290670122393c144902f056e093c3f54e8d85ba2fea743c6390ea20f9461386391d0e3a2e10c8b9c9d0f18e473dc2ef1489045e2cd8117043239ec14887590ea21cd41f28e871cda09644118e4f20e13a1e3a883e51cff0bac17682e7144939ee2dd875f0ea21b241f2913321921a9c12c82191cb72fac1758bd4822f086408b4e4185ea2922318c2c10c61045e2dd875f0ea2166c36487590e6a0f9473d8e41022e396c411c24f04b240ea08bc59b0b761d7c3a886c91cf61d6439a85711c9e0e0c0bd81771046096412d8f03006e045a720ce411cfe17041788c289cff2e4c5d0838d172139ee89990c90d4e09645cf4e5580561e760248de10f3a01aa411cba110462e440ea817307d23952411c38d07262e4c9618b2a8fd7168c2e3887f110e1fa441187eb080139c63f282fc9cdb2fb41cb8bd29cd300bc697cd2f0801317e2d18c5e9ccb168c2e34e4f8ada15ac7274e5f97ae0e6c5994e5ba5362e4a72bc535173539565d08b2b07322e4a728c8a50d6139066258c191c820e349618c2698bf00ac6f68049103a209440f87e90f4a1e3462f4e4f8582090c00c82889c97283451c8393149133ae3ac875119d539065a793cd189538f694d92c31c6f2f4c51282ed172500261fa80089c6b161c9a54e3183fe4cc23eec1ff25190a6e14d87dc861715f41854d5b8a4a356a717c02f080134ee3b58d3a950f160c5434e2b8eda4ec2712c1f9279538663b79374838713ac0e14e13a7ba499258ad29116291e4627587909c23162c8e44e0f84160552706c52d25a1232629688c8918f150c4634de9853637a26d4c12f1b5133d612a8cf49c130e4c3d844518a7611426f9c1f9263122c637988b090c70844431481b8efa206a6dac0371b690f9e3c083e69bdb161c4374deb8c722e726f4c0850bc609ba6edc5252689376634e937c8b53169c2d487669b8f14d494c4dc584124f4269dc4f11a750cce34283329b8309cc6a74dbf8122023439e4dbd8aaa4e0423f4db584ca480a6d8c6ed1b6136ce0ef81d7036d36c60ba848b0a7614726d4c233067d368e25d84c12031367e2d182289b230fe42db909e922f245c2bf4d2389d6348a66ac4f30a66404258acb1516422c542748cd49b1b0314310847e9b1302441454d7b8f0649d26b5c6eb05fe0eb46b1c38103be0ce26afc6671889340e25084b9096e340c71d4d5b89ca22dc99e85509aaf07e40c84185840606126a9c1f9032535360fb931e9a4f0bac17a8a429a471dd49d447918eea07fc3c893c89a0735b470f4af78eea4f02515c5bb07e6348c2dd8d4d1a4e03e40f5854d0ec2152c57b8d9f1c76387c25c83fd241a124c92d8e23067a006c2ba8a2b1a05)) (q (ReplayFast.packedGroup 6 0x18745ce8a27143a24fc5d08779284e4e0c2bf886708862284a25865f0c9e0f94447838703aa4e6c2908b989c7b522498f84f303fe18b431782b7022e1d442818e310eea51c443488a926460d543808a451896019ca3a8149070e4b0c5a747019c7a1c04a05532383fe51c4432883f0eea13245ce8a27143a24fc6c6857f080e20bc9918b8f19ce196c8f65489a5a22b52a43c751290b0ee41f2531fa63e310a718ce311891520e28086cea90305d40db547f8cce1c3aa3ec5390a3d515ea2b8550825b137c09684d8a8f70254144547983fe0464a3554778f824b523e2c7c503214d069a093da90770d4c41d547583fe34ec33387431c31065607f8194a8e705d429d851e8a7b14f497348a7914e1ac2a01d4030d6151c627b946f8eea155a94ecc1b0a66059c94e8550a8db47a42a8546ba59a1542a34c2ff23d935669a08d58a8cb518c5f252d1a5a20b9c17689f2a8bf04842685439a51a4c0a49ed465167124ee5f682e5152d1e766478c771d4e2d720a3c1190f7622a40a3825b237118a64bf86288f1731141a68c0a811307fc3bc945b28be13dc513943901120bb45108119273e50a43ce93d4811307fc3bc84f70aae219441f8543143a24ec49e8b8f270603146c683cf02324e7ca1487951a5601349ea806501be02243c5529fa53e15525dbc11b176d519e62f8c48a8a351446215465969e0b9450c5463951e0b946214a27944e0bb45ca5461945a0bb45cd545f85ce0bcc2e08a4309ee50e2a2ec1ff03f628b2a2dce3105ce1bf2a2cd1e90aa5515e8f48d52a8ab13b45f0464380964f94321806aa8a72fac1728a94a8a32a3c1698c6aa89f28641698b58a89b4e046c6544b8ea21d7c36451cda39a512616a82ed14b14b6696c944785aa0bb45255445a88a0bb41708bf8a88b295416a8a42905f20bc69554438ede14c42a95441940a0ba4582543f89061342a1ec353068a3232a1dc535073221b2a1cc1ff1d21358e6948d6291371dcc44d412d825a125aa1bc119260d50d617f8d34a867046419952d583f20e3c96a54318a3e14640bc924a822f165c08b542f94c60ba463f52db8efa4b6c40d542d997a2c1465b942b8eea50a2453c8a1114d50a60ff9322a84f1de42ab542582320512a11c7790a9d4c8e9de84f7264550866948d63283f2914746ce8d184d47568ea8da4a83b470c09a541b8d0a0d3435a4e918ef23a442ab540d8aae21a443287f3107e11fca068c30a8333cac31c8f2ca82f47440a354158e121c1487c44138b4a104aa08d1f90f1a5042a09c87f0fd234aaa08c5c70abe1812a07c133067d50369de8c04a817199c35b4a3d983e0bd451e4d2b8b4a34aa693cd271849502660182f5146d4c6698c930aa70b07dc1cc889ea6cb05a49b293849da712f47694195832a07040cb4629969e0e1c4c083a10772306462586291be5501e0e38190a7ff1d44943527b8a6a37cc94a8e2aa4731fcc19951bb8a6a37cc8f481969d4f1b6c29a92ea9cf739ec17391ba9cf7282c1768b2a971b0b3c5c68b9d148a0b645fd4e5f9cfe3a9c73d4cd9a57e0164162463b99c22c942768cd8822f086408b458185d60bb453d41178b0218ec08b856d0ea239fc44781d904160b3c01b8c8101020e8472f4e55869631fa727cbd3068e2eea2c0c63b022e49ec10c858098bf31c41698a948b03164c2c093fe8dfb28c41768bea8b031d4416782b7111e082c0eb85810ebe16742cd86c9280e4fc472788610dfa317c5178a8f152a28145318e55273d317e1729239157e2f945f58bbb05424e7c7a68f6f18be3d9a37ec2ed0dfa0a8431c8f6ea80f501ca0482e5157e2fac1a69405177550265178a9506aa2812a03c2ed05ce28c44f9834d14425016188833ca7ff086473f53f1a7e23dc41499070a7fb3dcc15090fea7e30a8414a8f54a4f718ec08b93f104321d4444782090ad61d7c16781d7007602ec93d831100320cf412253f184324fc2694cd2905d60bb416a8a4ea7f70d5458253f99caa3c041278ed89cab096c12690388dfb43ec78190d90dfa395481d53f7957e2f4c1a28bbaa7e70e8414553f19cfe18ea9f4cc7305a62a5a9e8ca9505d232f2756cabf09e62f92167c2cf05da0b541738a1e9cff39fc75653cd8a721cca9e5d3ad164a13cc67053c7960e13cc65c53c182fe0e129dfc05d048548269048070a76313dc50253af80923a82946c0cd251919663bb81fd0cb14eb627a84f1163d4e263428d3aa6fb0ba465b8cab197a080c062877508fe4e042ab4e8b83c23a2c16242cfa6fa28bc1678a56a6fb0b4c1728baaa6f328141698ae2a6eb32cc2958cbe9a5334a453c82d114ad3ab675688b9145d1e76014879ca69b05a49504da39ff6368c80f534b87420ee460c8c4b0a6a18a42a9534989ee310a9a2c6850232495a73dce7b17394cc63ba81ff09ee155a3d9c0110f654c9656984eb159d4c7e52182f317354c6627b84ef18694c2e56b8c4509da30e25c6cb8d05b60bcc51a482f8faa20bc3c74b8d943a0b845c6530980562de292dc20524b54bce4fa82e115894b665f882e1146d19669de865907bd4a6e1a38ac6a5331d443af86770bae1b22745c375012e4c0a31dd2990c763a2c08b483b83fa20ea745c5930b3616743a8875f04320c745ce86c918923a2c94d52998c76045c94c8751111e082c0eb85930b361d7c364859d0432) (q (ReplayFast.packedGroup 6 0x13c410187750aae219441f847f10d222a43af8a3d186e4d541a68509181928f6624877504920adc2648a3d181a20bca144341985e310c52280c50c3a312427882030eea155c432883f08fe21a43f98983246a1d443af834115aa49d43f58c27181a0d1c51384fd186d0d062038c4904920adc09b92650a06132441793bd181a04cc1a08ce69a4f403424e8ffc9a3b0d146084acda02a18e48094a279152289c32f93a8947b08b409991d90683196c1a04509845a28f2022c0450a12349a056c7d105f901163148117008a02b468e87510ebe2b3268ec62d0c5e210ca4a4acd8bb6520a421c5db281502b60228509015a210a51ec3030675210e314862d0c5e045c3af920d147a49c442187eb28122b342758c3198420bd451f4acd8d0a1de456682f5040a0d1c51f942710d222a4513865f0d612b361e787790a861d6430e8a3b1842080c06293830242509c221886910ca214c43c879509a2058428684810a42308a056c509015a13c490640ad808a14243bc86290c5a18bc08b861d0ebe483451e9271108613f43f5937b24525024203848b0c9e1a145668347040a1d643a8925b1a760e1c0568c078e6a30162348736959b28ec6118203018a14946de40458a120114314862d0c5e045c3a8875f0bb6210c33786c89087479417a89750afd19061fe83f909b1011609b8acd2632210c9d38509108e07fc3bc85430c520924316862f022e1874a1393d510d221943f98641185230e4607949307960bd492d868b102618fc022887901c20d8c738879a8c8304dc5669319108614243148249056e18740ff942710d222a43bc884726aa1902566c8430a1218a412482b70c3a132432048479a3a36ba320d20d28120d340ff87790a86483451e94090d0a4e7c27b83cf0232509ca1493d510d22194107882f009200a4454883f10f2363423c806b23721ac432085e511d21e6c2df85bd10e5210e314822d022e1d7c989833b05860c0c17f923500424c0a284c5090c521ade2ed875107ca0c7ca2545098d6e18a4420875124ea14245698c2d181631149d38a430ee61a141e785490ea249d4569861d018a07ec1f283b707720e845a68c47182e1e4636d816724ad142635b862910821d4493a861d0a861de42848c3915ae30c49858c0f023607fc1e7868b0aae21a4432885310f213442408a470a861d6430e80c527061e54221850d02c2148461f4045a63207fc9d3930727aa00a4035804500960124a0645098ef21adc31488410ea249d428485430eb218745668ac713ea2b3c1e781210d0a080c06284eb0aae4e0c43488650886214c43c879509a214340b084810a422b42284c7790d6e18a4420875124ea4c640ff855710d222a41f2888f03aa523c0ff85571066150c3ac861d180a301c51b87910d064e0c24084430a423024284887d079a0e846004841a6ce08b443046b78c521adc3a5c7510ebe13ec2ed86ce8d6f1adc3a8927515ae31140ff84f307ca223c1c3820907422d4407f929c8d6f1a84314875f1d461d4493a8d5f0d6e2b4c6168c0b0f16290c3428119079e15243b987590c3a03140fd8d8d1082211c42187f30f921d2c199816106d20be460b83a107011ade6af86290ebe3a8c3a892750ee61d049a68acd13ea513435b534d8ee607fc2ab886910ca22a441f934d291f0d349a3d429273e4d1c8dc534d946e36346024d5f8ee618a43af8ea309921d4493a8249056e20bc9a68ad318161e2c34293bd0fe21d0445286b11abe5214623534d89920adc3148249105e045ca4784070ea249d43a087730ebe18a4751875124ea0f94447838703e2075c104855709c22194240848b10ba4d3454e8ad10a6605a428886d907722b629a6d4291682302407f934ca91f1d7c75184c90ea249d4124862d0c5e0adc4be94910ef2524ca4a948f03fe20bca388865107e36348f25495921615faa49c9890afd52464bb857e92fb25f42bf548fa46a242ca14896ca91b0c0c19e548b868e46e2314c6291cbd289e34581210eb21d7c42987f3144d522618192f6999b1a0c08d84ed03fe155c983886904b633329cdc1ff09ee51c40a38868a59b13cc0ff80ff259a4a229aac4f302361e449d484ad27a94c7e370816d0a2138f68d784de944f1344409848105f219723a0c4f509e22b4a35bd42728464a240ff8531153a0efc56c46298c521d4493a46b38d6e1d04359470187422e42314d489263e38f431781170ea21c042ee8a270c5252243a8875f26aa19bc365535583fe13cca1388690f760bcc3bc84fb111e28fc104811b1cf603fc0a1825727a9289e27981ff0ea22e745138a1d284e21a443288670f7620fc3e08d8d080e4e6c5cb811b07ca223c1c38209165603fc299935502854e6e3af84fb09be4c8e0eb83ea9c7b18b431781171c7a4794179898324694796475857e9c7b24fc91a4701a90e4c7c3a8875f1c7a1b3ca4484f303fe1d44718877528e221a443388a911424c8c8f283550e0230dc6258667275147967188775291213cc5ce8b9717421a0c29886670d5e18e48f283e4a64707fc718947110d222a43ba84f30c5a18bc15b81170c3a4c8c1aa81470e0230345228c2f189637640628531080e36f271ed31f0ea238f49cd948b0c530f9444782090c51522e316862f022e0bcc475857f281719bca25539ba9124c7c27981ff0c5a18bc08b87590ea2) (ReplayFast.packedGroup 6 0x200c9878a6c96bb14a40b491ce961b1d44a42879101122c3258cc53528b23892586c751161a07cc022875118d631cc52b877509ee14d4051855307ca0e84433947718b12c369438b588f2302243c84a81853a063a3c8d1cd288a358ca4384f703fe011417682d514b6358c02282ed05aa1d443c89287141d1e4602285ff0ee6358c17682d50ea20e6c29a855310ce0f9445083a127b62932386c019019e4c0a044c7910e1a02240228a6f996e0ba45474791808a0bb4175870d011229da386c70d01122c7c3868089008a0bb4501470d81121c34670804505da1c340448a908e1b4ffc3a894850e1a02243c84a6b8ed629aa3c8c7510c3a51945c08cc719c62a3c42081f30a921dac0628c8907ca0f3c342811907421e446504a6b83e613d407f866728051c3653788410ee6011417680890ea218741f28a7f14c20e1c1dc83a10a921a145498a6b26fe17fc36d88b50cce1c32537c04505ce0224a30480983f2059ca13880906d5299e01d91ca9347268c14f829120e1268e8338295219122e683e8f568f3b0eac3ce47bda59a071c06c479d860e3a1a314c6710cb9036607f92a08113150c0228751011218a49e8945319962a54592888f07ca2104062820304120e1c6468b87079e046405183a10772329467281670ede14d48dd8df3239e04f406c462981121ef402287590ea218743ba8d5f0c5228145778b0d05d21a14582888f07ca075410483871552028c9d6941f27062bdc43484431632214c29084810916517c58946299abe02243de80450c5222e4a178685069a2a0466646299abe1dd404487bd008a1d4444782090c52298c50c834d02324b32314c75107ca0e1c447820909ee07fc3ba83a107721e741a693470c511e765ae879d18ee323ca0f829523f918a631489a2811301143a882ed01121604503888f07ca07fc104838714360e841dc8a6f1cf62a62044c04505da0bac3a8808913fa223c1f281f1041227c41c383a1077227ec73d8a088113357c02282ed05d6022473f8a5f14bb0d349a3408983fe357c02282ed0ea2223c1f28209070e02241a683a107722972044c75107ca0e1c447820903fe357c02282ed01120e841dc934714bb284452e8a671cf717fc7534d5f808a1ef43af8d5f0a1239fa6afc7bd0ea21d7c7514ccd823207fc3ba87590ea24b3469d8a19152e0f1429f86710e6d2a063ba82b70c3a0ba41018b05285a51c427b886929064df2314c4f70eea0adc30e82e5283e18a46af8bba8c5313dc3ba82e5283e03145dd8865285220fc3144089808a3a343ba82b70c3a0b9c17692d1144207fc27b808928e218e475849a397b60b9454047bd999a1ef2489c913069a268a666c045022e333491a8e7b26964e6c17689ad069a24729cdc8ef069a237a9a5c017004201143fa8751111e082405d83e50c5a045c1d083b905164f549f84e7b93d60bb44814ccd908248d43fac7f5138a250e17489008feb0bac17688f685c71fd44e282e312b11fd617382eb12951ef608b80451d1a1dd43fa8943246a1ef473d893b869a4e6a3fac775127648d43de87f51cf60d546664e7b91ca242617689588feb23ec17689d88f7b2474173890886670ccc3fa87f110661ef445288c7028a12fc358493d9cf624f2746d45b28a5250e91a89ad05ce250a49dc93b19ce0fe491a493b87fa48d235bc93b05ce0bb4519413384464f3a022c133269601145c68a450d6e3a32a4cc10502a9525e245865ca83f080c2ab534ba69604cc022875124ea507aa4ac1690f294a760f9929d07bd524e16e8966a92303fc0fe83990a6e227c94ec815102e1eec3e1929ca80704643429402a4730cf419d812f04851f1e91c87c6a91f0ff41fd851912f54d1e0ff947125164d1a9a5c133148a01149a581331d19520e513882ea69704cc6248133188604cc56a84f70ea20f94447820903e21dd4099934aa68f13dc3ba9346a6970e1c4bf898126962d3aa26c1d507d1503608984e0a813108427047418e822b5c2798c44a7231d643a89390a80f07fc69d53d58bd2186a9b3c17307564d5617f8380a69b4a2c35952d988424762965c1f30aa621a443387bb0f824a76a038144a4cb101c1ff8440a41b4dfc36d8393116a1c3a770c5471c1a1b64459c85f11651d2e0b08520832f169c2ee4133808a358c09983eb04124834a2285330ea20f941c3927525e603fc27987792512219c3e08d5702ce07c40cb88690f761d2c77093a702860e8406b8a38a41b2cfc8f2c2e114193b860228d63171a04cc1f581d70ebe0cf43a883e50bb60c54364474b808a2e343a581329d47223c0eb948c826701143a88d6324ea4bcca2281ff239a04cc2818ea3008a1d446b1927525e6473427a875f111e0f940eb8209070e0cf41dc83a1062a0c4c77086671c32405c36d80ff168504ce02291cd0ea2358ca2281ff02663a8e96c834d0d0a34eca428ee0826701148e687511ac61d7c099833d07ca0e1c1dc82ff1dc2199c70c86db1ce32fcc6d7c2e11471357e5138868985f0c1c1c04843969e0e646254629905e11fa1a0c76b0cce1ac2022c1170c5201141a08983108648d251ec53301fe15449658142868329146218203185e03144c192350ea218743af8c490eea13c42ab886910ca20fc23f8407068228f456a92750fd64dec6138c0d186e0d1c5134a3d985e2914062861d1892))))) (q (q (q (ReplayFast.packedGroup 6 0x4efe34b94888a7b1ba429e538f8d3a503a992c5b7277d11463788450a6330ecc9c747cd84261f3208ac119022948cea299232a6174c2c98c9324a9731dd42a954b78496096482a54b5806e52ba567c4e509e62b3aa27d44f24692f765f38bdd09de2af2a59c8cb1f6e12dc24e900e99d7014c6754487890e2072a58c4ad1f0d46068c084ab203d52be2cb821ea95b2e6c55784f7173d52661a88b2091371a142e0889a991752641a18351191552ae87794a9849e40daa53c27327a152962728b1298fb31f41a48b02a94743bc12d8efca8ab515456084eb1575515627b9454a52f0bfc94b54a189d22f7294ec77b2539516ea2d8bd28c6316c4318529d81fe4a72a4fcb93173e0d1c5c7549d8b26065aa4dcb8f17362abc9cf8b9ea8d7135407b4b6583fe51aa553cb65154d526665c834b18f952565e88bb9068e2f9aa43c9af184d3c9e25d84a31e4d520e0269280a8ef3f4c7f184a91fb151c61a8834b180533ae2d882428c2b18546754ecf9d9e130425590ea9d9f436c25690d09d9b51c47668ecf09523b5aa38d471098212ac79354719e3a12b478b5467807246eaa2bc1f928ad516e5e2838b16714d2e7278beaa41340dc87782551df9324e437802b24112dbe32d934a954f324c5b74815954e2052423c847159548a60fc92289927324c1c78c24a78f085c012529b908e4a6c56b4eb1875a0e0a4e3d3c709ea271a40aceb1102926bea2d8b4f07122d9a489c913135d516680484a91ff1355e0b485291aad18a63ac875f0c51271e2788b029227271c1a9891299ab03fc66a4b65a8b22d941c48b4ca8cb04f47e854618cea1b22a2dc39507163062a2cc3950716305aa29c3f907ee1102553ceb103fa07dc55347118db6059c388544f878609cc18392968f8b1b640b4852f0a211c463e28710a6f718bca27867126f55146076865ca89f0f0c3ac87510e6a33ac3389234935f26bc48f543d9e0a035c7b94e998eea13ac74c8d22a85f01fc133542da61a201c4198df2a82f4c6c6f952e9a5d20b7417a8c72a807199c278853126e54ffe026822aa7e34d6c43252e38236505c9d452838a6e4b8a907c76b09ee483a509ca13142a0e4c5344b0d961a4c3293ed27d0afd313e6279282937f23fc4cc82dd137d284e1c6839914254f7e0fe81f314294f461d48382a75b08142ab538384d20af2929d25314f94df63ac875105660abc39a521b877a486a9bdc5e9259718542bf4c4f989e0bd4965521b8c32486a587c7750d0613ac587534b81ea125a627cc4f18fd4d1e1da83e4a683042c92a46fb90f21bec3574d5f85fe357c1c052e9997e0b846304ceb878633aa209c04d08254a0e52f928314c54b5696a93df06a60d3452f52d594f6281c1a28a64989f0b8462752d18ede36f2965c2dd18a54a0e16f8a4aa4a7296c16f8a9698b74a0c92982f518b54a0e9658a8ea4a732dc16e8c6aa32f4a0c8cb8cbd05ba31c28cbd19724a54a0e9418a9495bb4b4456e89fd05be27da62dc2e118b54b465828a0505ba2b8a965ca5505be29da941d19714f531962768c6498c713dc2778c62950704dc541522982ce515a4e3c913068e243a4d7c9c7068a26ba912c535268148361d482ff193d47f612f833ea3bb1ddc1ef51bb81da044231dc63b239a46ec58f51cd89ee13bc66951bb89d62c4a849c7750eee32da83ed0f10c7243ba543c5a1150d4136577834716091076a1e841c9f8b162c91d4f57809601248264eb1840a07e40ff8aa29c7b36a49e24db1a0ae0ae48484a8b997e2dc41c98c949503190471e4a278b46413240acb0303e62dba3fac1f923751e762c58ea08c3b023c04681ee8113187404480450ea249d473f474b9f460a4c849461d822e01143a8808924ea34a43fa92350ebe1fac3ac861d05d20bac54a8a6314de1dd41a382050e96206c40a88171066231c27885250a66289c5458a191b622a123a5c395071228643ce8a6c8c3b022408b80450ea249d469487f5246a1d7c3f5874b05da160452f8a770eea1a14278875124ea0bb43af8a771a5201fc5408a730fea187475885bb0872056c07c810b142a07e429992891d22219c150829f25d13ac63af87eb0ea249d452f812114e215243ac861d04ce0884160822f042e3ac4434886510a61fcc268833709020be432e8671063e489453e937f14d13ac6a13942303e2148c2928ea326d629d2540c2ed025213f40ae815b245207c410380f90916509c50a8a7510ce14cc0b487c1150206423a5c75f011201143a892751a521fac3ac861d197a32dca178a7919561dd42a183cf0d0a080c06284f1283e4df49c1886910ca101c22188531d4e32bc09084d10f2a12043a592829d4f13f49bd4ea3a35652640124e8789fa477273dc683241901e6103810b24d606e403c8073266d386617f8d351abf077c19e4ce580260a22670c01f022133367e28fc70d4e3ef2535c34d14d5332e3539184994b03fc29b876f09e64b2a63bc6db072238623c8c35318ed02260448791008a0b4c16a8a04991314d49878c89100e0a843e192d4811302243c8804513ee0bb45714ca1a92a1ee2644c39b261e2c368d393da8f2302243c88c89161a519a644cd29008931de27a9490961b521c586879101125142586c0450f2202243a88b0d250e513a586cb0d0f2213dc3ba81ff008a0b4c3a88a970a6a154c1f288650742) (ReplayFast.packedGroup 6 0x40ea6cfc2b90bc6367c005826eab2b0c8c3665317877a4c5a0cec29f03395626ac490ef096e3f7aac4c3232b1155a608b93d4850f17bc1434c5d8af255a216bc15f05ae3172ac9c0cd08a90b5e16c82d714f1317652b82ef18b956461da93d8ab1f00c4200558d876e3d7a9d8d3b1151d562e01b8215010147ce8f99036ab1343bc25a90fcab0f097c10f55858c8a0bf2ac1c0af19c1560651283471441504640f9411104155feabe9017063a449aabec323063e3faaabdc2b7264902ae14e80aaaaf3462418f9122850f370c1438095059555de8d491ed257d55d6094869109fe1372ab9c1f90a521552a37c20328dd55c61e7868510f955be093860a801b191400643ef87de37b2ab6c0d71e2955ae10594d0aad309dc5785567863247b2a00c141280136860248da0aa6354c495f5565863a0ad26d0c2511b41491e92385c8aac7166c10f5561804e4752922c245248a015c39e555f845a0b2a95bd3bf256e0c942cd867aa89f140474f536589ce1ad299ac2ff256d0a6614c8609236a09c2995c1670726064a960c52f26c947ae3c192c09aa70d1499a4b29965228cc17a8bd696530bc41798a7c95f72c94aaf8afa964315349954afb95f62c1c50382f516492bee5038b2916421dbc8f583a315f6513c432886710061f0445083bb155614d41c98167261a4f6c6a982690bf202741da82b4a89f47ac590944f15560eee1dd8f5ea89f37cc59451eb95ae0bb45924e2587420f92344c655061d185630a944e8d0f200c29a86db02ce4c341c9937f27b647ac71286870d120a6aaafca0705ea5214583436b82ce0daaa5ed1a12332081c9cc94bc9b830ea46e0555d883a2c9293ec03524f9556e1e781190f91556617782f1151d555e33285fd0e15212e0ef8380898f154c263884b10cd55563c183e4aaa7094412a86b4985f1bbc6175551877a5402aa7d4cb24ed55361d083e2aa97197c39b55498a7e53daaa3c6750d9951de34986ce9d9f3b3ca3b554596de339aaa1c483279154160729504aa833eac7d7c6a71f5d50762e885d70afd3a76a0e81ee908f3a74423553f8b16161c2c69190aa7b127425a8f9aaa77161c2c69188aa73434c87384ab1fb54fee1a893faaa6f2c941a78cbcaa6b15cc2b685dcaa6715dc2b885dcaa6347648d455199bb24c949c754838d260cf29a7c30106714a6e3ac8380a16b4cdc0da4e9f80fe056a055c02d030e02aa74ec3db2535349e6939015229a12ac8bb4d279a4e12dc25091449cef07f41008a0285f719d4a8c400d8b460ca412985c910fe1fa43f2822b001a0bea714c03d2405351e15494ae9a1f343c6a38e289b0f0a3c6da4d47a16a3a7c1918d6d1b0e12ac73b4d0f9a1e10bc0d84d0f9a8e343a724c20f2905351e6a3841b1c91351e2338d470b760fcc01684651d3a475606b91d4a16b13042548d871b6e39da7e7d34f10dd35663b78d589f9742d47e784a91f9542d626084ab216954be29a81f926e5376e2928ddb267a22daa96c52b116d4d5e2969356aa57075c447552990be2142650cca10289549e1ec862f0ecd54961908158a5bb07e496e551b862a47b20bec17d2a35548e0948e07840e055a6b4ce071bf212f46b45521863e0c641c0551f82fe1bd41c04e7d9cfa12ac719551d9c6610d468c551b82f20092a8cc77f0d954cee99d83dea5f705fc97d55178a721462a8ac6ed0de215fa670c01319c1544e01d80ba800715242a280029cbb543c72e551189763a12a87c02f2a12479c200550d80360442661c5490a8e150c66140039056209c41b881d0896000c20055098a921514a84550b8a9215142f084489b3715242a38d9a886f10dc7555509810e112a93ec0ed0049100e1fb840324f9541e025840caa0b192417d55038d5a1732a64c53f299154063c083e4a7270aa49c954ff8bc2113aa7ec02700d553ee27f848ea5b7509c99f84d28f8f081496d40df81be037407087c6a9f30f5c3498766a9ef0f1439d54f58d221b22a79c69909bd4e1e1bb9386a6c7059c9b1930c8caf0b1c39e80cf0489194e32b86530ecd53c62d68244a34f469c1b754ef8db64c348d3870ea9db19343258766a9d71b64295870a9bcf041c08792bc9bcb379c6f281eea5971a3c346857e8c1f183c96554e98f064a1aa73d0e721e612a486951d39a22474c22654e38b9e538aa72c779283d538e2ea909ea9c3181c99680a8866b088c19a448f8d22137a038c48f0a4101be038800100dd537e5d38bab145e0b745e945b38b661d9a5d3cba705ea0b7c50f4ba7974e0b8451254dd804a4af402982caa9b7455c9518da2a9b32f5451882f517d5535e1fd83f708e95356295848322f9534e30d8474a9a3049c0aa42978b2a0a5c30d54cf8c9e12428c0ca9505d231228abd18122ad533661485811979532e2b585730c3553261e386190e75531e0fa839b01464d92a5ecd89297a0a2aa62c5eb0c35530e05c81bca9830f0c39d54bf945606c2a5ec0970375475602586390b06096c8ea4b31871a2cc2576c34f06862bb2a5dcb3317ae0e4c5e04b89871a2e22675c2c119d552363bc876f197d2db6299852516d92df6299852516f9522612582592081519e2c58e2e838714940e146318be218c20d7c1af28cd3ac63758eb0a7bf07ec9ef50938ee6424aa42c781290950ce34b948c8a131a5c284540f869a50ca97ec62b25f9)) (q (ReplayFast.packedGroup 6 0x5644488539b8a8615244e6497792ee21c4ac889211be6246a4bbc3cf03ea1f2408981210afa15c42bd857707f20ff4ac8891728ee13820c2c55503ea15f42b8857b0aee0fe41fe818512ee262c2a480c5273621044b683cf12fa37cc43288712bd2556c3ca890b0226048493a89790e9e1382af4c3fb07fa05a40b3897b25f625ba9cdc18527361552ab8c91925f624420c2c5550a460bb405183fb07fa27b41cd818513c24bec4dd89e50db656dc14a942c830b07d40b481930f82219c0c289e4a8f3521447b539b93060bcc49f49ef87f20ff408c811b0d0f26ac67389d48aab23fc480958d11c207e429187790aaa2194433885d0f82228434389030f0657dc47589ef11e24e6c1c383e4a7370ff41fd92fb11fa05a40fc852303224e5c48283a723d603fc46f49ef8ef207e429183fd02ce0e3c0c889ef120a14e447e80ff116e237caba88fa93df17fc9ed46878ef2148cac688e103f223e42aa88330c4215241fc83fd13de23c41e6868711d64e6c43e86850d0650a64778ce711f54e6e1fd83fd0da61b6c370890511fa1e041de944d0a411a1e4f788f1079a1de4291958d11c207e447c855510ce22843e0883310ca18842a482b707da0b9c472884111de1a1c342890510fa14e437088fc93df1de4291958d11c207e447c8555106618842a483a311d627bc17388e5108255c447749ef87fa0fec97d88fd06ba148c36c86df0dba24143c083a713de5134a1a49ef91de1de40fc855510d222a43f983ed07ce237c9cd84f728f250a4a0d940f01f6168c2df87cc91331dd4998854f11be13acaef88fa8a5323dc4f788990f0624041f58d7b03e2075410483e511be23fc9b788e1070e1de447e81690a5203fc94f489991f22404310854907ee0fec48187732c0216eca99884111de580cafd83cf0d0a21e4432889911fe57fc998863d11be17e4aef93d924ea056c23a88fb24461e040d684eb26de2414af4854eac03240c48088f92c021704472884111de5814afdc8ff09c6240c3b9854911de0f3c31086852c0621e443295fb0a9d5816a2995ff11fd580e1fd83fd0da6146447e86d9290a2412affc06100fe57faafdd5fb11fd580647f857d0ae20fdc1fe95fb22f64544254918f290a19eaaffd39f11bd57ee29985252beb2384ae888fc93df23dcac689eeabe357c44f3877913d557c63b9877513c957b614582c693df23dc010801713de027405d83a32bea0854af695f12aa2258417989ecabe357a4afd55edabda0aacaf855fb83ea57ec99595fd928a0bcc4dd55fb8f82219c6f995f992a60bcc4f255f58042005c4f780bb2bde210449489332bea24dcafbc783268d57d652e9591120d57ce4948ce7125d535e179892293df27bca6b95ef92460bcc49a54d7a90a535c2fc89ef2bde2584af983a3128a25641c986db1b8e254aaf9c5710af6186aaf7d48529ae15c42bd861b074657baaf8c3fb07fa4dbc28c81e10eb21cf2af7c28f05e623761f689ed11ba26ec98e89e4abdb0fec1fe936f0a320754af5c74d07d1534e1fd83fd1a2d27be1fb83fb08ea27bc2b8857b2bd527be4f794d307460a3c1f689e511ba24d44dd941713d9534e30c94d693df21041fb83fb29a657b41d184752bda18644e88939137a26c42a480c503ea059c1e683b527b224844f4955b0ef21f7443889dd29ca4cc4271897513dd57b62b8857b29ae57aea42861aa9a715c42bd83f707f61be410a94d2abd357a4297853513bd57a649985271261579e29b8531126557967d480d71e61578e3c3879b00d9578613982b4abbb04a426d49c589f625d634886409297447489484a3221123de47b95dd138a0bb44ba82151295577e1fc83fd025213f426d55dd938a0bcc47b55db87264f6aa8bc3fb07fa1ba4a8b55d98a765742aebc1df03ae06e28b9d173229212a48c255d587ee0ff48b9914909564042ae9c0b908e957460ba936ea927524c47582d111d9524e1749492ab9f34d4375831b0e6d5736103810b0371572e17f9482a6471a4c991833cab9305bc08381b88fef07fc90787f7281d4e661039398a903081ca4055c7871a500a402d30d100a4e12392ca2d05ea2f4238ec7250e3a1d9aae2c5952b452c361c98b0cab8719dc36644978ca6125aae0c3af209556feada8be4ab7b564410f55bb83f214a494f55b9871a4f6aadbc53503f24baaadaca2d05c22ea2ad9c5e90bd61d9aad8c4f702320d349d555afa876282a558cab105c227caad6c6191cbd5686ad082f305e227f2746c6170c2215fa718ce8d1c6156ae54b82ef197d56a63a7888eab4f2a3c1778cb6ab4748d42bf85ef0e79329e1e081bc9713568c55f4b678e9a1972545ca8b17122d9c1cc8ca697130e2c5c455a583b21d4439e51b583d246d44314cd389e6334aad1ca0505de2c12ad0c9f3156e0bd455f54cd8ebe1d44367466d8cda19cc2bf54778e9e4d1a908d211230d51566df938aa6931e0ca3b4b07960e0bc456051f1a6922b528c0d4d923020bcc1788a7aa3032a541778cbc8b0353348c0858123e14d0e9a194551fca12d47f95455896e12e48864bdda8aa2f725d6cbad05c228c25f0c4f109ca2f82acfd0d12b3b127c86d559b801a42b2acccfff09623fe2acbc329045554f6a9e8f9709523e8aa08c02f0802207c3c685c70b9a168cacb82a12821565eacb90569b3f0a546cf55978d5a) (q (ReplayFast.packedGroup 6 0xfe42e3875d0ad20ca43e8950522be1f9c8d993fe8ad31904132828f2576097c010903f053e0a441ee90570ad240923e8c2fd0b0e168c136475d84ca0c7c18c8021214a0a7c14883dd217215a4831426d865209b22e3c26500420ff488c829f05220f748bb90890ad306149c9426d841e099414792bb049200842bd83ed07f21924a8287e70f2646cc2b493ff044e09b415b828921090bf6132828f0c824aec12f82491b6a0fdc1fc83fd226a44fc8a590d3208e168402682fd063242b419495050fa208aa17ec64104ca0a3c95d825f07ee411c8698db52296453c2c286a729660c5cacd42658c820fdc17e875d04ca452c86985c7229e1b3435382151311171e18f83f705fa1904869801d0b8e44123aec3f705fa19044a0831f0eb925061fb82fd0c8221843aed1051282434a17ec3fb05fa1d74889831f10c30c74a59475d85fa190400e83fb21c6171e98b958b0b8e23aa17ec2fd07fa1d74a5980f9063a55fc25491188ebb1d744308e2f0eba00bc41287af010e029c17e864107fa171c87387d9895243ca2e3c01d262e562c74842fd8b8e0c7c17e86190fb1250698b92668fb30c8c2be857112810bf62b8857b0c360c8c3ae809d0e561c5ca06948f124a14b4aea427181ca0d7c17e87d904e1218666d858707fa54ec8ba83230956404a2e3c3f707fa171c2c6858b23160c8c69345c790c2171a4a0c95b0cf521863ae8087005e19042b880170802207441288210fd21ebc8fc80a70f9e218493382f52b7a23da430c64107f20924132825f0c720b848af8d2b20a9171e3ae8087005e19041fc916108022074412881f0fd21ebc3c680a70b8e0924132825f230e415ca0882e11a55171e320843d230e0fe48b085a10c82499c2b880172b7a23dc17782f50b8d1d76320843d0eba21841fb83fd229645d425491888ebb15c48cf894123ee21841fd83fd0cbe0c8c18c8cdb22da45d4abc908f202642dc071835f04e219243ae4cdb887a19024adc3f707fa54e44ad8db10956336c88c4db187ee522a4adccdb2af92506430919f1f3e250418f8f6b1ef6336ca99494187ee3e241fe953c90c3467c1fe85bb2bf221847cb8f6b12821b347d186a704b2256a4a0c32309563d0a430d5f90ae2467c95d927323ee0abc430907712b218e46d895e9030a250283bc2592951218695d82af0ae247dc93983fb25720adc0c288612bd246d483583dd20ed57a6af490f0a36b161c31c91b4abf3467c95d83f71f1249cc157914d220a18e4afc92b9030a0f7486955f987ee411c1278958a33f08548cf44898a8e151424455f5879e0f2c1ab5317870e4c5aa45ccdb2209507e6bd88f6a7b71dbc5ae533d87fa439a98bc3dd27b223da8cfc8eb1d23260c17a82e1030a259a58cc76f1631380669c8dec99b70e1c1ee955511ed2646130824490970bfc19d83390eae212a1f7c5a107dd23762c5886e8c8323743208991030a240416d88ec9323190446e82f11201237632082ef05e60b640c2899a90c3438c1ee91128c830fe41fb84412bea176c2dd83fd2be219044f2890113d6507c101886910ce22a43e08861291626b467389d90d062c3c3578353123a467c66d9223126a03e429992a90cce26eca1a89ec90c30fe41fb84411202176caf889e5283e21a445489eb0b76061447b899b05a6260c1da93d9123a506c4d695511ebe0f9449a874f0e9a357c46e4641abea0fe41fb84410bb657c42dd88611322190447f82e1133119062a1931705c253941768203133a264c434886512ce18844548e911c0219f43418641132938063579551133e1bec38283b51c014c5e2a188f9120623b431083d105aa23ac9ed95f928464cc499e88df262e2412afcc86910ca21ac454889d0c7a1becaa88904a7b719f4341864111f521861fc83fd030a0bd448188ff040a509c43488a9291623bc673886111f64f6c46f55f591ca256417089412bdf0bd40c255e987ba4492a6bc7570e9a1b2a9ffc5a527fd52ce1fb83fd1f6e453ca3cd017095645e2a06c31f064606f29f8c7570e694f6e1a98b0e90c3049c116928f10c20c5c0aa539b9362339c4ee533d8a4614d429395f492ef0f3c1e8898c926f138ca594915821606d22aac53503f21dbc2728e0d267a154a294c67d2819061647b8529030a24542aa939b2b1a24d4a6b893314ba24dc3c1934712ed4e6e2aa958d120e24d4ac8897785da249248ac8f7030a2454ac68928922b23dc42081850a521554af7958d11ed061647b85290aaa148ca3c8185122a25dc1d183f907fa4e6c4e889bd136227a406283cd02ce339c4ee89ed0ef21f729cdd39b076a4f6c4d588412bf14f6e1c986db03ea56dc6f9942d0bf2219c13487c1056a0274995539b8746268442095fc92ef24540c283a30aaa07d429183fb07fa0f3c08c83b512ee4e6c4d989b90a9203146f988650f2a05840b489b70a421d349a3539b82320f3c0fa852302ce0e4c9cd89cd0ede13cc8e780d316314e6e1c9816702320f3c0fa8549018a556c3ca81d3117e1efc403932b261a027413482b50bf24f6c3b6876f13c925de0fa89d1137a27a42a480c502ce556c438921713d924560c2855512ee0314ac8891492ef4e6c0c283a30aaa07d429189772b22248448789110db60e4c0b383b507ca246c48e874f27e2485aad4c20b024e51dead4833c92ef4e6c1d1897702ce) (ReplayFast.packedGroup 6 0x15c433d835d0326064406c80f9124255ac03f890520ae028c4c5481b92061f9c3e189e903f2132c3ba88af0aa621944388819117e1b4c1fd83fd0dc2278c29088670f820e2c822881b255224841a880f924de429603f8960917f200c3ba8543133a059c1e68879117e267c0c2838b10360d1c1b78351136209a49898960917f18ac4e848af8a6627a23e1c1832bce0e4c481876b0db6060c2be85710fce19ec1ae84cb00460fdc00b83fd0cce1c3ca9788b5117e200c40c87c30222447c45783c907b6061485248af876a23dc9c28215115d1f0e2be85710fce19ec48187c307ee0e4c33383fd223e132c3b586db0e1e22d4401952f03060d7476790ad07b60d441e4821512a542b60c288f7076a42962be85710af615dc4cc930f12f91f0e36d89030ed60e4c333870f117a1f0c07c92a911ee39ee18e93d8926b199c2a38e7a8fcf545c3f348b38d0622cc45b491f87ee0fec30c95d28fcf240c26583f907fa57c43f389e513c2070c29289d919ce26b448f854f10d222a449a8185133618ac4e749358d0a132c1a3886d0d620e241c5865f1306532449a491f87f20ff40e189d919ce26b434286e10a861494460c3cd099621e4432854e8fcf57c43f389df1396150c1e684cb07f20ff4852893103f2059c94488711182061447b899707ce032c48c87dd2ab6247a852c4cd11830bd447e47e7abe20f3448183f907fa1514370816d0fce1a1c748887d101e23044d58ce713aa120c9ab893311fe0efc17a88f691831514af88e9112061a1c43e88551182132c69389d511fe404caef891b03f6556a693c48328bd1f9eaf887e711331b842a283cd1206070c2928d270d0a429443c88651131429631088f88fcf05b437083cd0406356c48185450fce132ca72887110ca080c1fc83fd214a42b443c867d09c2044c3e480c5139142b631089c8a14b132ca7288650d0a21e431086232bde264a848c6210c56266a4f5c3f907fa1a0c342891e932b46fc679490393d626540c282f51205423e4ec87e711f542261e683d1131d24b643487f310ca2384844908f0f2a0314496508f82c205b44958d35286a0be4a078928a1130f2c1e88185124d26761fc83fd0d062672842c3fb07fa21e49bf86d91f2d41de2be85710af615dc1fc83fd0d061a1448b8ce7121d418e1fd83fd10f24dfc36c898f25f6265a82bc57d0046061447b92b904160ed41f483250e9e4bbc187468787f20ff434186850d0d411e2a3854513a5404e06289cc9ff30fec1fe95709dc30e4c9534e2f818603144c949c987f20ff44d28ce71391349e1fc83fd2851348e4ec82e11311279e419933093b71dd426583f907fa1ac4691899d8d0a4e6a4cac99d13d60b84481498987f20ff44c68ce7132925d606588f892b70fe41fe86830d0a57ca497c0b9194d247e4e98ce71351241e265952f26e607fc483475d84da132e4f384e309961d744ba891e899b0efc47b44cb93b638bc693892f13d2579c4f28e9109961db40ea84cd26de277a497ce2f13b626246938933125e0fdc1fe94d313be120c2969141096a19d48be44cb89c6276c4ad89891c5e3a446938933125e0fec1fe95e720261db426689df26de14640ef94d72a4a132c24e911a899b38bc4ed90071a4e24cc49783f907fa120c77084cd22b538be272892f93aa349c49789db07ee0ff42998e2f1ff2450425a832322f93fe6693892f0a6638bc4ed83f7093a127c19191529c5f276c1fb83fd1ff1349e4ad89db07ee0ff4ae88d2713a627542928e2f1ff346547fc84a1228138be085895a9a4f042c4ed95d107ee0ff4272919513be120c7fa84b32281262669384e51311256e717895b13a9276e23589daa04b567c25a849d21d509c632482709b63081c0da81df02b1276e4f384e31b6213944ed875d123f13cc48f49db89e2276a6d8c9e709c625d46d88e2f8afa15c42bd857712b613cc48b4db1a04a47ac47b89e709c638bc19186cd0bb6139427189751b6138be81291eb11ee138c4ba89e70a460fdc1fe944f2576411c49b867506324adc4ee89a71c5e0e641c6892f136a081cae0504789ca279a812c3f707fa0c7c18e893693cf138c81289d512ea1d744f384f5123540964ad84e713ce411c18f832323d6513c812504789ce279c4ad84e307ee0ff449b86cd063a176c8f5902593ca254c17888f6a0270e1c1cc91eb11ed401e1e583d1030a26627cbc9df25f626e2748c6211399243617a82e1030a23dc4868d7b133921863bc862110c221f248fc4f1123d1f9e17a82e10fcd38be717807f129e0d0c3e34e2fa8a6176c6d8c9d905e2253a693c9db09e2275266dc53f1265262627389e692b71394274891a928315f42b8857b0aee24cc4dc897d040e042cae04861906655ca3f3c18513291f660b495ba89970fdc1fc83fd2206132c88047d18c46273a3aec3f907fa57722e3c3f707fa171caea84a7097a44fa2e3c3f707fa3fdc80384a3202115a694782fd115d0b8e171826485fb1a4c19d426d8eba1f643f3826d29660c742e387d10ad109b63f387d905fa1904132828f1b6a1d74a9d92bb04be0fe41fe917522be41542d2826c8fcf1d7443087e70eba429418b94b28fcf1f64132828f0ae200842bd829f05220f740c288f70512540430d90908fb30bf41fe90e70fb21d761fb83fd064654e4132828f063e4aec12486411b6a)))) (q (q (ReplayFast.packedGroup 6 0xe5c2c186210c4a189c67b400992061dd426588c10a62153c43488a90a1a15f42b8867b003a111413686af01960d441e583db10661f9c06c80210af60fec1fe850b0ad24bec17f80090a8205cc1d5837d042a0a22004c54907ee0fe41fd83fd22a645948be916f2176161c2d08477042600242f2887c8ad3263c168821512dd142e95c894505fe15a2222c01d0996240c46085310a9e21a44548444819700742658903118214c42a788691152032c222c26d0681032e47b801d0996240c46085310a9e21a4454850d0eea15f42b8867b01b209b435780cb2572111412e82531dc610ec82c4445928a0e8442540cb803a09b412480ca84db0fe41fe8ce701b2240c33e8683136a1d7417f92f70a05032e1fc83fd003a339c19384cb01960d5c09b850304d9032e481877509962304298854f10d222a428686af0fce1f4400e832710ca20fc3ef88330a9215f42b8867b07f60ff43fc87fb0fd2470422292fb0a16418c43e80cb26524bf436c8d9927fe0af2285c3fd07a23a044cb84831311111e1f686d90dae1b5446c8872888b036448183ed11ae42244dd887d0b7e16f436b86d510e900762658903118214c42a788691152036400e89a10d0a088c1a08911068e061447b898f13760b54ac8896e803b132c48188c10a62153c43488a910661dd43f3854901b200741e7868504460d041a3818511ee424443e86d9115e3fe200ec3fd07f64bec2658903118214c42a78867114214343ba89a90db253ac38785f9070e00740c28399072e24a44b6816b8172578200ec57d0ae219ec28689030eea230426585310a9e219c45094eb0db2219441f8869109a20cc43887e70a9200741f6857707f20ff44bb8247131a18ac065932925fa21f422384450cfa1a0c33f8681134e577c270890f022607fc3e4850b02d6130c26290530b1600c472448c18a1a240c26583fd07f603644de92fb13c614942a788691152276c429899d0afa15c433d83f9118226c467389dd090645f48bc84d10a8210ec2818113268123061a68347124223dc457c3a127b1143626589030cce0ff41fd80d9137a4bec4f185250a9e219441f886910a621c44ce86630cd21dd43f3854907da0fe448289ed040603146c6862125ca111428689b119ce0bfc4ee848308124f242688921023a4bdc3e6875721664d9c2a0450d89960f3c693887913ba1434aef955b12411f9e48187e70cce27423f3c0d91206132c1fd83fd13a226cc4e6876b25f6150c298854f139621a4432886710661b6442988a910ba2284a7587e713921a0c44cc48309a2071c96747e78ed6132c1e786850d5e21f431989ce84471a1411147c387ee0fec1fe913b22d212a48b7454f8eea153a1d9c685068e1ac21b2c17307665732146c289248509ae1fc83fd136a339c4d041c1a20e12a488d41938eae1cda0b6d5b9252a4ad206cc16d01b2240c0c98933117e0614010835d0af60a3447b86672bce1dac36d857d0ae21f9c33d802307ee005c1fe826b211a420c2558fc702225644492839128061c3c0e091a684d703644818193126622fc0c2892711ee199caf386db0afa15c43f3867b06ba132c01183f7002e0fe41fe826b04ca2494ac881110a06241c673835f061e3f2c858416d832605b4ae8836513be14ac457436582da574448181930ed61b6c2be85710fce19ec1ae84cb004600842bd86670a6222fc1b28185061e0a3485d909506be1c3c3e188bc84470d34a03416d8a4614ec11183651206064c3b583cd09960fe41fe88af0a8622fc0c288c10cfa1a144f584e1131a05b4089812920ee07fc2a988650f2a26b406188989183148c48c85430ed61b6c4604919917e06143e8d0910fa2264a45fc6db040a571a457c1931206088c1b286db079a277c4d5854510372794343876b09963a4443d88a92bbe0d041a6891a84470d940c989030996088c4ea868713be26ac1b1cd272a5254b2111c1931206199c36d857d0ae21f9c33d857b07ee15dc1fe822306c60e4463b9403122e081408588f7076e447a3e1c8330a9d0d961fc83fd19ce411c48181930ed61b6c2be85710fce19ec1e683fb0cce0d944ea868713be54b4241880f22d6457443e847713990d960c989030cce0fe41fe8ce7064e1dac36d822313a605b41b1839128061c3c10288b5030a200c970898886c7064c36d857d0ae21f9c33d8903099609944bc850306c6500c10188fa86c70d741c683648447064c2be85710fce19ec1ae89030386088c1b1838d072225ec1b2c10b042a415a1b1c1c30db6500c10188fc8447064c48186670996140c48c8c7704c9064e3f389e90fce036449c8193120626741e685430eea0d8c4f1852503862774111886510f2274431089ec86c71f9c06c95d91271088e46381ff2bbe24820c9c3fb07fa1b4c3708cff13c503662be85710fce19ec1ae89030996008c00e80210af60fdc2bb83fb07fa059c3e188af13d21dd40fc855310ca219c43887c1103222fc36986e113c614840ef881b030a23dc146899f03260c3c4d8824706c6064406c80f91242383c7da822321490d8e1fb83fd06ca0d8c82f9065095241820c9c7c30fce206c47b890313d207e42658775115e154c4328871103222fc36983fb07fa1b844f1852103aa064c4c5c38707c5064e40d88f70f861f9c48188af13d207e426587750aa6219c3e081670afa) (q (ReplayFast.packedGroup 6 0x240c3ba8543026e0024265802307ee005c1fc81cd0222256c498811d118e21a445486b11f6e140c6738929023224b20e6c0d900124c6417c80cb003a240c26581cd01b2002437593670a7e247c1df896d11de0ba447b41cd83fe1dd43428119066503660b480cb003a07fc4818775026e002406c84cb07f20ff449581cd2a2e14fc4db8525118e21a43dd88a9039e051407c85c70a060f1426495d704d61384342874f0eae552c35841cf819600244818353099905a6481801d0eea032c00480d9099605a4944951710d226dc42981cd259a0d34aa1826a839b032c06c8119023609aa0b4c0090dd60ff4481801d0eea032c09b84cb07f2047c1a987bd259a0e5408982650a060e1c270874f120600743ba80cb026e002426583f907fa4a2443488a9259a052408980610c82140c270867d0d62197c603411f80120af447b401d8196002406c8903099626e480389ef2a2e277c47f81fb2026047c47b8781074e05a400e834d07d226ac0ea943482d3047c0c280d913720024010857b1266336c48f828c823f23fc80980cb03f60024a8b89df13de240c80384cb0afa15c42bd857706a600744998cdb123e0ba44be401d8a8a0072065c0092a2e036448184cb004215ec1fb83f907f60ff4065853f123e05a446b89b9136e23c448881cf05161dd429282032bbe45a48ad91412116231c4da85e710d22194341885310ba13440e385110dba047c260810b201105a600480cb0a7e247c010857b24860a240c2816911be0ba4485416986ca0022065c0092a2e032c08ec11d0a4a14cc498411d926614b44ef40cb8012545c48184cb023a0f548038687123623fc49989df2026032c0b481f50a8a07344d58d2702421b1a0e6c00901b226e40e688f711fe0fb4177895287db002406c89b91ad6073411689be87ab132c3ba88c72512080c47041cd84160f5208ec1cd023a0024a8b80d9090609b47fc83e711ee0bbc4a882e9042a25ea1eac781074e0fa20e6c11d039e21a445483d51206032c3ba8009099615f401185710af615dc00b83f907fa07321ead5df211d073e004951701b226dc48884832bbe26d208ec8670f82219442e886910a60024a8b80d91206132c08e88d7137224ac4db88f112221dd49ab95df0e861b7436f89b5099e047c22284c107ce355c47b839505de25bc10a8944823f22a4426890309960fb40e7411d90d222a40048903099615f401185710af615dc00b83f907fa04740658775023e073648b90770222339c0e686b112260af61d39500839b243c32f8009075a1bac481802107ee0ff47678347122606143c083e90e6a07549c98eb0823f047400495df11f60f9c47b82f513b1032e065891a823b219442e87df10d222a442688530012545c48184cb07da1a0c26784d1039a048408e88db1266277c4d588c926ae179439f87450dba047c0e7c6af098a130c2d0858700621f2a08fc0090dd6005c32f83ad1ad64a5c70c822104d21d3c15e8735133208b46a3411d92061dd408e80d91ff20024a8b84cb10d2214c481868309a204844d488d9039e0734267854710ca20fc454884d0df20fb44f089cb0c424b9420488790bca047c35784c50b8203e44a8807f24de50d208fc6630cd21b8a08ec9030eea132c43488530d0613440e3886510ba002437c83fd0a1e14442f286dd07aa111408e86a7023e10e421d917b1e4a11a4235802b22fe3e641d68b790546447208fc4cb07fa190421e9174823b240c33484cb10d2214c34184d1023e048408e84cf099222a406c83ed26ca16843e6933d0a0610ec00483fd07ce3bec84e88f7119a0bfc17a89ac888b240c26588530d06133c1fe83f7099644fc8a08439087611a423591431e2e4514ab08f8687ab132c481868310d222a43ba8853099e1abc2d0886510ba13440e385110dba1d1428785e5024207343ef884d00120fb426284c30062161c200881d10e6083c10888d5119e0af446981851ad60bbc11688d0803b03fc6504009801227a400e89030cce1dac00487e70a9215f42b8867b01b20fe41fd83fd1372401c34392fb13be14aca7583d5116a421423b87c308d245c200ec00901b20fec1fe801d0a563e5a136c3fb07fa23f497d88f0803b007448186670ed600243f3854901b2132c1fd83fd1372401c34392fb13be1b6438788bb116a22a484283410c5626640c2834706a60d444d5891b12a60bfc116928e803b240c00487e70a921bfc3ae801d200e26ac136881b0a0509b600480d90afa15c42bd857704da23dc1cc8397126625f405c894084db00241fe83fb01b226e497d89df12061a1c803876b0fce152426583db030a2664315887d10aa349c065d5df13a900761fc83fd19ce0e1c4818667001215f42b8867b01b20fec4dc89d50a064bec4ef94d50a8205cc103846b1229002600e826d001206142658903118214c42a78867114221a4454850d0eea0d0406583dd0e290f568b2846922cd032e46089030012061426585310a9e21a4454834106a21dd428686af003a15f42b8867b07f218e406585a10b46413c11689588197240c3ba84cb118214c42a78869115214343578009030a032c31c858306820d4406c83d50daa1b5c1f683fb07fa111c43992fb11ad032e4818009030a132c46085310a9e21a4454834106a21dd428686af0796219c45088650fce1524387870b10f2) (ReplayFast.packedGroup 6 0x14c429288df25860ba465a48e183ca148c0ee81bb0172239447588e108ce128c6fd48eb8a9a152c61a84831879238646d88e511c20e5c29587530a964a1c65848e58a4607740f281b91b6e06ec2338e1f0976275a470c54d0a96335c2418cdc91bf14c454648db8a4607740f281bb0eb61d4c2368738917b01240258cc0815b1a2c409844709a619240568d2a91773524550838d154514261168509042e086409586e310a9203e45e880f1176214c44c44478d16517a19ac3351abe0cf43a6844691b3183430987bc91af19dc337857e85570aac27884f315810aae55e84f517cd069e15581a7239523569f2825d1329234e37493cc8fdf1fbc8db8d9891a3199c07f8ed6919f0f0490148cd8d0e055a465c58f0c3517565678ad309d230d2297c5d50b9e15fa144c52f298d05fe0bf86f507524d5204cc0990bea0a22464c20724de06d235fc2032805183e1a391dc84f70eb4307827b19e215fa35cc5ad0b56017c012437b8fbe0dec0c045cd8db2149c43c8865019516462d685910d7e1ae4a7685f30afd172e2e685590b9516ce0148c968b5f16bc2d943fb87f60af2004c0092b45230600495c48cdb002433648b580123a32307c0090c1d21560049370903700249bd47fb801231723f8c00924f91f9e004941c8fbf0024a8a417d801205f23e8c00921691f3600494dc8f97002499b47c38012538a3dec00925951ee60048de68ebb002497f473f80122c4238ac009278d1c4e0048e3c8e2300247514079801201e2385c00926b91bfe00493c48207002408146e3801248d236fc00915e11b7600492128d8f002484f468f801246b2343c009235519a600491ae804b0024012457f801215fa331d44918bd196638186068c83038432287cc82db1dc40b6451183f21442313c1f91631143e279850e8c4b1dd449d41858962061230ac3b12641057e0af8ba68bcf1df49d645e58dd251f20bcc2051ced04ae095934e80e305e403845c78efa52322bec3ad252d0d9604883648af7002495e4577879e4d120a3c349028d15c61c987108ad307e494f45118ede4892287c1f31479045610981148a1b07cc941450b8ede3222267c39b24f50c2e34b830a899b07cc90744cb868a196223bc4f716c9111e0eb83e8888b08249994409825253ea1fec2c50ea2076444743fbaa5222da1b1c68b06c50fe619d83390e9e54aa1fbc37d03aa57ac1bf43ed83fe13cc2ab43d58e2a1cfc38943a783f214d4a5c43358eae1d3c1d0944d07010cce004861485c71dd48dc42638b5a098c92e426b8d761b043b342658d1e16e20e7cfb7119624dca3c4185896a127c8a04133896212bc24d9146804714b429b853319b9007616b94de802f56845c44009801223dc13582f505c623ac00488f704d60bd4178821511c9002617180090afa15c42bd8577002e57dc4be401789960b8c13280090a02005cafb890a802f002426582e304ca140400e802307ee005c1fe83d529d2044476784cb05c6099400483db030a092495c81ff0a02073c135801d074e509c19a886900ce0ccc3f988fb026623b21eac26b0ef20f6c0c284cb05c609940048501039e007401183f7002e0fe41fe94e902223b3c36183d501fe05249668fd51fa63f7c08c811b0056348c32143d5801253a417195f712490cd6135801d0012132c3bc9437260e044c08d80d9134d0b8e13582d505da0bac0c288ec84db4bd40f088c284d70024480826b030a23dc4cd878305a60f941da898284d7240413582e905c509ae480826d04d6499a136c26d0012132c3208501039e25641ea801d13b2279448e868b02420bbc9d581850f72266c3f8833484db09b44d643d58012132c03086410a02256448e806712010cce487806711dd09b6199895904da0bbc48043a780121a4c2bb831924710d961559386866709b44a182e3842a260a136c00911ee1e0c0c2826d257254ac06c426d801223dc171826d26450b8e2ed800884db23dc00487830d260c64364426b84da002426583db04d6140403f82e284d70024265826a857b1a2c693428d840e2452136d41f00110076004801d0a021d7200ec01d00121a8446f890d123909ae2808640839f271400441cd82220c9208fc77f28c100862ed8266803b008400e811f11ee0d3c08f88f70012132c147826509f608544a2894f12a641146ed89232bb2254208fd5f700110086010843b0eb90086004811f0bb6099c010919d02d2524c47b41698f060f9418893228043047c00e80210af60a2c0c29313068a23bc174896c823f047c4728909127d047e124834f030a2e3208ec7590e6d007600e8345023a26b417a88ee823b05a447c801d069e047c0b488e507fa0fec97d88fd00120bfc17e822d0442572c0ef81130d2638641e5835d0996241447688ff0a4e18ac08e92b511c221941d587df27060df20b4c0090d26047c00e834f02d2572c17f8e190226077c17e822d12c2254c3b883fd07f64bec4a883cb09962d741748923127e0eac4614169803a0d3c1ed835d0a160b74174821512cd047e00e834f068a002408f8169018a26944a6822d05fe0bf20b4c01d068a23bc00e834f023e002417f82fd045a239208fce2f12ea23b208ec4cb120a4f6c13640d98d260cfa065c76f0aa5007647b83a12aaa002648180cb01b200241a9811e80130ff41fd80d925f605a4065801d03fe))) (q (ReplayFast.packedGroup 6 0xb4403787a106ad107e14788bd0082172c43f888711121fa43d1879921921fe4789825f2086233c7f8813f06b60b44695841f2221233e1918317226642ac006c58500191fe60a0806f05d20d6a2e5c28f0082432445e85cb0ff244cc2c285c90b46410c12f8f1305da0bac0a0806f06b61e863fe87a08ff322f419183191fe242ac09f88cf0ff21ffc3f487a311c23c4c12f90430b460ca416a822691c304fc176806e919f0bac1ad48bd8d5a43222e1c5870b424f8c17385c28fdb4a3c9c784948f8f00dcab144ff8d2213fc36547b58f6a1f1c80784bb1fe91f1e25184a51ffd1ed6a2c901a8f5713dc3ba941b23a256c23b3c09703dd1d9634986c88ec31b6c1c9952e8eb71a4427d86ce809f109421d84de800f001c0274591800e16422d7c0070b5d09ae003826a8ea7001cad94497800e125a38ec00727311b76003871c8d87001c74e46bd800e1af2344c0070d111aae00394bc8cab001ca93461d800e1872329c0070ca516a600394ec8a9b001ca7c454b800e476a250c0070b5110ce00386548853001c9d143f5800e49621f9c0071c250fa600386dc865f001c8e14255800e1d9a0f7c00703dd07de3b5947e83db07dc1c5933b255107ae1038db302b106ee58184e515fd06c60d884f3294106c655d84e51579055e3de86ca81c7001c38b87210c1a49642bf400f9e9e097c75c40078362003c0ab80e3087a07ac73984ab0376343c003846b1a8507ae0d880e3001e35b46db8e950982360a0eec3990f8d06c60ab81bb1a1e11ac21e800f07fe077424e8d031ada23da007c90b001e388c071c43b02ad003e0ee81bb1a1e242c007846b1a65003e0078007087a055a007c90b001e340c711400f9216038c0f58007005a003a071c087010a23ba007cd6d1216387c07181570852385c0f594bf009a377c0d88253041e0fd400787d511fe4ffa0f5c43f02ad07962b785dc83bb340c0ee8e3b1b2612746db8e8283bb340c25a849f1ae236dc70f415782ae07ac2a681dd03ca0cbc1f481550a062c546c188e11d2a342c01481ed036216146fb825d249239142568d151ce507b62a68503162a3a546c181eb0ec210cc188833d1b9e07b412a83f283db1d940f6875303ba098410a8da70596223c423832915b60b4457544338a9a140c58a8e951b06152c1928d5d07e712b473943e9865e07940ab81eb0ea615340ee87610a9636dc3f68317063a0cf41f483f302ba2c544518e731b9e38141308da706520f7463c848318f50fce0dd8d0f1b6e1d843ad83170cba1fb42c9831d007a1d4c2a5925f0216150439a860d0c3215fc2e99202865f055c3b087530d9210e436542558376343c2a6854b1602124c1928015119e480c1e1854083cb055c3a9854d0ec237d40f282550a061b242198ddf065e13046b2432f9b6e12a46f1425583ca055c6fa926d1b6e1fb42198de30952377a0f2c15703da07ac3a9854d03ba07943b086cb02ba2c546f2415784aa055c0d88d6d06461b0c6c18e73121612ac711425582ae06c42cd81bb1a1e07ac2a681dd03ca152c271815d162a0c8c18f86750a8206d405c85db23e9055e2dd83f30fda055c0dd8d0f04aa118c6ef425583ba07ac2dd87ed02aa0fcc515891104aa22f40148d6d027601b43cd87e919ea0ca419783191b990cbe51582550b760fcc09d88bd005201b43cd87e919ea0ca43d087b50376343c2a580e30942040419781830b06150439583191bad0cbe07183f5027628ac12a88bd0052083c3d581bb1a1e1d4c0ee854b00da1e6c3d087a50fd21e1c3da87fd111233d46f080c7020257d42e4832f068e060c0b286ab0a82473c39783e9160524462dd83f30fda055c0dd8d0f08c633f20abca2b1ada055c2558d0682af161c01881dd03d605543d585bb0a9a22f412a81571222140c350923d110e1e8c036813b0956378a488c4ab1ce5243e617857e921b0854a10490b8376118c68741578362138c45e87ab03d615340ee83f302ae16cc94892469213007c1454907940627fc2758a06920b2f845f349038d5a38d2480c6d1048923fe19483191b9523f6353800c91f716b44c848f984c24a12470c1ed03d607740f288e091e3149c59a42ad8bde0ab2477ce1d164636ea476c29f100123866f28d0b0276360a46dc5d30afd06ee47088ed0a461d6c3a981bb0e72236c253849b11de23c421983211b0523c646d84a707e523be47788db8eb623b43a9852303761ce44708d6d11b6387c25e88f091ef001c69f48db91c235b447688db0eb61d4c29181bb0e7223c61908d7e91b7337c47041bb91c235b447888db11da23843968d6d11e237fc30c81bb0a461d4c0ee81e5097a35fc1f495cf0a962a9c292853316da2d2c1c48b6291e31194477c4a7094623841918d7091c31d4c3ad852311da238439948ed8376152c01188ed0a4a14ac5c248ed8a96008c5bf853116f5238647788e11b6e23b425f8d7691db364c25e88ec91df129425188ed88ca38ea470ce830976236e2328e1e808f011caf141bb83760c7c46d46c383d60774361925f087e055246dc8e10a4607940ee88db036e23b425f84bd08ce38ea476c3f31b2612ec2198d7091cb01d401248e183ba236c0f587530a9a1d840ac86cb162a3a5425f8d8291b70c740ddc52303ba07942a581bb0172236c47088e511d714c42928c4091cb236c47087530a96) (q (ReplayFast.packedGroup 6 0x1cf447085ef124e1b9429f8929037a1aac39b8581062e041c4bb841d0e9e073432e936b09ea124c26487f9053a3bcc86390c301ae009c26a8643217d1fe67b98f6d097611947b344cf83c207643dc81b4801f003c167800f022e1fe4147893d2a024f641f183e50d6e32040ea81d90e9a1d443c1839b0e7a38c4470892b123e0e6c15080a31e2644bc12b86a7145e133c516491f9efe3e0448f863904b21ab4353952117ca1d845e248e18b2e2c723fcc00f1cfd1e66a2785c38a0256522d9c5010d9908963fc85b30e2907364bc8714801f045c147800f1a520f8c1f281d503ae1d3c3a687830cc6073445c892b044a170c48f82a1225e1a9c89945c3853e0a74aa042258632548419e855c839b003c69483e50f061d343a783e303b207549ec9501042e086408b828f163a186ca6583830af217b404d8713048e006c18782970399003e10c825f0492045c110828f001e0f6ca8093d907c60f940eb81d90e9e1d443c1873d163a24ac2e188e1083610b411284df05422c547bd45e599de349419245c3853e0a747618fab0b863e3c20d842d09be2c547d0400f845e08c410c825f022e08840ed828f0bca22e415f82c11256003c38a87f905021e64470842d08c608941508f7f1ef63df435684b10b02235c7c147998afe0a3c14f829d125a3eac49486711f5e1602007c1171256097c12482210f3223842168463044a0a840078f7b1efa05042598977020a3cea470c92b12a60a8478980d711c1254e1248f7f1f02003c7ba85830c7223740158923103e16843c68f772a0610847bd4799853e0a741ee8ec31f56170c7c7842d08c63e847d38141096625dc0828f488b87161c0158ded104a207c3cc878d12c20d6c2e1814112a525863568d3912a73e842108f929257258414f829d1ee1179611682310432097c12481170442076c14785e912a603343fc80090e7a15e458e923f012e24ac4ac85e50b02260c20e8137131e247c23484651322442489484bb22612646353956d221a3c542c38c92923f247c7bf498f851e0a741ee8469154e2db47d286a71f51260e4c18f651de6431c86580d70b0a1a948618465084242f491d90be93070a747b78f731d6e16143528f6b08ca10847b38f69005638024a9c28f046217a4117822d042e086412f81170442076c38a89790e7a07840ec82910e2225dc20e89590af217ac30683830bda11a4232851f125a260c4a98989052648c4007492d87ba24b41768a8a93070c8c076898305263e0c7be84a51ef1260e83c907f094a41d24acc9290c350a464ac8291053a3d524bccdc30b6705dc49d4117851e00ec2d991f5022e3d7c72f4117822e02ec6df8b8c8b6725e414785b31ebe50822d9c21912f211b412f824900760a3c05d91cb0032023c04989a308ce11ac69483e52a024f641f1874f0e9a1d443c181d70bee147c331873f1b56091c2cf89830b660d5c14a8953154a41e22d9c9a3064616cc14a907b0d4e41fa2d9cf130b6644ba4c1c291053e259c8408eeb212e00ac4914979851e00ec4a28dbf08d6119c117802501763d7c3e5822d046211b412f822103b6041cae695c903b21cf449d8d890af217cc2288983131e10744bb8989268625e47838ecb096e3c324bbc97705d651024c7d0bd218a12f47e84983853e260c1ee841d12ee26244c68f1b1daa12dc796498d828204ec80a498984d613ec24887b502763b324c1d0d912fb43dc25e8fe092f73b2c09f8f0c92f3050409d957c92ef27f41768b04883b107417692d492eb04ec7f5496f9de65194861496d85da0b545078a5b2582294a4b3c2ed05aa283c1cd8a5a92c33d9415090c892b7003c09d8f3a92b33d94149906686af0d5c89749539dce04ec7df4225844a4492470cf13225e432488585b30b0e23847f8495182762a924a7c675129b1dfc39a4945822e25024a1d0ff21ee12fc7f049418112502c371493faa7e324a49dc27f121f086448747d59a564fd43ea493983c207640dc49378eae1d3436441a997aa13ac5e6419f8352067c0f749338a021a7a498c28f05961d4404485db07ca39fa496ca15073629f22f4c75f0ea2045c04485e927aa19b4364492b87b2165446089270c35132e2658a6280d7012403549298f7a0fa238ec6870e39249e39085a8924b31ac27b8ae29247161c69749218b0e39a248fc6a71f0524763e581ee923703ac01240558d0e015248cca3b146e0d1c52349178cd2138248ac71f0941244e3ef851892231784754441d883a4134aae490b88ce3ea226dc66909b523fe32292808533178c14c48f78fbe147a0bdc17b11df05dc01248e18276095c64941e3804e078a467c1d926010f5e1eb812703dd22f66a78b6e910f0414086857a866b0bfc1d083348ff309f40bd93110e791e8629b81f68b97393c1a88e5487ab199c29b83d48b67432419191330b66442c25a91250b96108488845cb8d4e09741f745b3a266118c216912b0962449220fc05b00ae07ba1abcff11e26444416887a5104a0d5c895841f08c6442a20fcded1e250d5e78982d10f4a20946f6910b085a12cc89242d184ba346a112c28f0082092420f912f1b6a098478990c92086012411287d50fa61e8c3fe85b30ff23fc435483232265089614780410492107c8978db51e26098482190c90282089419490ab06320c5c89984b91fe10896024822505a6) (ReplayFast.packedGroup 6 0x513c36689ab2396069c4bb83ab085248fc1458cff0af226f4233898886c732546578363196526f6007831f063a0e1c23389a293570d940d984610a820f2403889aa9347268c4de84bd097e436a4ded0d5098243e24d1d1c71fa612ec7ee45eb801e099c117828f043225046df871506ca0afc1108509063e085c18e822507b2472c0d3858103660eac3888429247e25dc67f84cb136210744a189bf0bfe4dd214ed48511c10896147846d044a0a74007831d0b2e092418882172b1a0ee44a0831f11c21cf40ec83eb08ca17aa3fcc023137917ae0f381e10af603dc467828f29961d2c220850308d2132424685eb0c871fe432184bf154a12f409d8f1c8c87268c01884c1231e3cc48b295e50c85268e78c9151226e268c7c547f98ff2368c01189bd199a1a9c1498f4a937b2e2c2988b828ff33d141498fc28bd71fe42f549a3804e035c32147f98ff20a4c83684bf20e51d2e0f381e10af603dc4678cd900b212342a089591346266c3a589bb898212fc8a449a393464f2c1768da30d5a2bec2798a9093473f041498f4292b317ac4ac899b896e12e4259915292b341ac1498f6a8bd73ce41498fbc844b0a3c112829d806e097c14e422584ce08c41478225001e0c742cb83d90622085c18f89a313362564366873d0af217b42f584fb03c2079c2bd80f7092211a428f49a3842e003c188826704620a3c112846d063a165c4dd873d03c207640f3857b01ee26f44c989a2937b0e141d694c493770a3c2c0800f063e085c133822f0462089418e88e10e3e1cc41d683c513264ed44ce89bb08ca26f24dfcfdd21f212b487449bd9d9e536c353925093772db41758b7c93731a6c34b857e936f18ec17689079506241a4dad059105e458a4d9c7df02fa147a4d6c4cb135a267a4d8ca7d05da32fa4d6d42b133b29bc175899c935709fc2bf49a98d4a04f457d471d857e09f438e49a7850e0b1a4d2c5ef0afd268e1e48469036d268621d86cc933f297c1768c7e933b0bb453b499b87b217bc16089588997003c1c382e905d6132a202c1e703c2264c202899981ee15ea4cbca99152256dc50d499594c62814a158a8e93270f64393860d0c26194c2bf4991801e0e1c4c882ed196e51d465f499194fa51d453b405983c2079c2bd946b00b1263e12d892282ab07640f3888702a9260e363894e92f725ec4bac14112e924c65b8838f192924ae495893122621aa489149318d4e1ab489348b9840e06d21abc35721910a263de86c8839b05340a881ee801f003c14781cd1719003e0078289053f0f8c1f281d9264d0a2673f81cd839a3d7c007828f042e0a7c45c85db01120a24a1048b9853e085c10c81cd1ebe003c1478d2912820a26144810710a90a7e14788b90bb6022410b81cd1ebe003ca108931053e21524bccfe11e0604f4878492ba196431c35290c2917307347af8d29042e07340078267051e4a344a282cb0f9a0a7e0ec846b2b910036353800c8523135c34f4289859621540ec93a4839b22e42ed81cd001e0a3c04483e303b20b2c3319501053e075c1f2874f067e1d343b481d503e24f6410b8289052207349ec828f117254041f181f103aa0f943b4874d001e176c04481d90596075c3a7833f0cc6085c14485d312f20a1400c892a92f3176c04482cb0ba636d44c7898312db108c02f4289853e0a3c04e80bb23960e0c14489a313220b4c1768c7316b231646358ae302ce14d427b94568513027414f85f908e64dac4b3896d051122e60e6897927b2003ca4283e504ce0f8c3a7874d0ea21e0c03b81d503ae076419f82cb053e198c21285b912560a4645c8291070617e44c882d305da31cc5ac8c5918d62b8c27b851092570a3c13488e11256260c4c7899105a60bb46398b5918b250b463549918a160b544fb834d1495263e141890e93071c549e1828492f300ec14780bb001e1aac04791cb039a4f64a4283e504ce0f8c3b4874f0e9a1e0c33181f103ae0e0c14f809d08d6013c9b5896705a60bb46398b5918b231ac5718c6312c1259e14f850b05aa25b42ff8a5a92c3059c313450b943229b45478a970a16295a144c2d318e62d641448c6692b728645368a8f0a222a5a14fc967053e0b4c639839b16b10a7e50c839b152d0736007828f053e36d42e985db28421aac14780890596033c163809503b2085c3888715039a04ac20e892a92a70e0c379890e8d5700ec900429f9a520a7c147800f04ce045c45c82691256142403f8977083a17a4212843b299a1b3416582650cbe07840f3893b091e1aac49682e9197e2dc465b942d192924b6531834514f11aae17582ed14e629f450a8a7714d213943b045e9929e124e3ab811e811f023c05d429f842e003c1478d29053b0894165885503c20b1c4708287060a34d2112c62f0bd1045e946938a801f003c2c982611cfe5554942400f822e003c7af8e7e822f003c1478f5f2842085c11781170d5624ac0078f5f04be088411287d1040e25dc14e895b05423fc409d8f12853b0a7c14e8f4902763b0a112c28f022e1aac45c8231057e08bc112923f001e085c3e58219045a24ac7af822103b60c8c0858317020e107438a86cd09f60a0436187bd0afe0694364874d0cba147c24946ab801e3d7c147942104be003c08b822103b608c4116822f0d55247e76086a71d891aae2cb828f099e00247af82490bd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c18f831d070e268c22e89b305d103be12f8945058d02ee03882250492003c147831d0622086410b8941063e1424163873d04620764066857b017603bc1dc83eb119e0a3c06680bb035610b407941ab8aa60f8415082951eb63cdc7b08eb513523d72079c28f019a02ec079874b088103ce0f081e70af603dc14780cd0176233c02c85030992123407982930542420484b908721323bac838953f026b1a9c46a40f38a82190c1f740ef8e7a233c369873d03c2079c07b82c704420f64007828f0d3e13ec07783c906ca047c4948bbd0d8e194c28985f681df0c341c286f5092101c60078071076e03bca17807101de0a3c007821723960c7c18e83db044a092412f815b085a06ac150815b026e108409a80f306b61ffc3fe87a3110a01bc7998f1b27c63c7a037c0d700dd03ce15089432a7e00bc20088250f4a03cc8b38f3523220b4481040f38d4e13040794135826a4ff426090d88357056c09b842107de06acaa088fd1f2a3e447628fad0b4200ac2f5892291fb1a9c07984c11f190fbe09a93fd09823d9a077c28f001e01c410b91cb063e08644a08311063a08940778267059607641f5888f0e9e10ec21881e707de0a8402789b7202a462c260914c87df079c1f7804f136d0fbe7c48f6b1ea23e8c7b18f9f2a7e23f21f0c6cd0e522bec148c98d1daa04fc79640ef844a003c18e8071063e097c077828f042e472c3668553045e08c41d0923f077208641c383e108c626cc1f782a105221ca69dd921087df1b342a9848b07de2bea245d2311d6604fc75e43e180e2003c077828f074248fc10b91cb0772089423a822f0462097c10b82190a821f7c9da83e124650a461488a99193a265a1f7c91f07de1a9c48589511e950fbe7d2895101e503be21680ee87c308bc1188219091a122c38a81a7850215fa077c22f0462097c147800f00e20e8491f821723960c7c10c8311063a089412480ef0d421e0ca7a86c90f7a177c140871501b6106417581ab0542069c01683e122b244e478d9155227a42bc1f8804b0b421614043821311fd0f86a9f84c122ce3cd49f7919083570f841f78ebb1f223e147c78f8d027606aa1f7d53f006213047ca8ec527de3eb21f0cf471d663cfc1f78f3c85d704d49fe84c11dea433486c90d71ece00a48ea429185da028c5c341238fbe525a077c219046203bc140857f045e003c03883a1042e0ee4112828f247e472c28184750a821f7c24593b481df0afc1178231051e003c03883a1247e085c8e5821912820ee4188831d108208941ec93870e2a0a2c2bc80ef08ea4ed42a040f39e8e0a8480e40ef81de03cc0f780f707c20a4412a41178f6a3b3409d8ece80e308941ec800f051e0c741888219042e250418f850900e20eb41e2923f0246097c74588550596045c00f81d903ce4e1c07b872902b210d4175472988760a3c3668581083a0dd2091c00f063a089410c8217051e2504284807104ce0afc11886c70246056c1e291cb075a48fc18f83d9125a10b4175c00f08ea1ca412a865305d524b6147800f063a089410c8217128214240388267057e08c4363812302b60f148e5831f085a04dc11282491d9e513c1478ecd0b0224b415080d7127e250e8ac86a722a924b62e388d31f221a9c7c648d3895613047cd45eb85da18e449f8f8c8247003c1e2828f23960c7c18e83d902461b4a1b2c77f0d3d048e14791cb001e0d94394812304aa17ac26b84298ca610a492546d38d9a10742a945eb851e472c1b2897708c617aa34fc977051e26b42c043658e660d943bf841c8bd73b34767813b0b8e0a847fe900d095240822e3cf3d1e9612a47a0455386ea2bec265c377054225e21bbd2311d6d0dd69fe8363054217aa1b1cf6b0d4a3dba175c4d711a612420d5c0290b1249220d3ced5203a40041f78ffc826b3ce41508fe0824706ac1064071801e142418f828f0432250410b8311063a0894124807104be01fc7458855059609fc0f380f7024604d44d0828f0b02107433393fc826b06cca2a4123934225dc13f828f0b0210742128365001e0a3c15b8855003e4e1ca2a83ab247e362421d92e70af21244264866709ea26d2038c00f0a120c7c1478217063a0f64133822f057e069c291827f00e2513c366897709c613ec4ce89430b8e07fc1d587cb0356154c91f81ef10ce04d4450801f08524e1c67f812305d30d8c17482eb12590d8e4cf8363001e0e1c176939714e9048e2168ece80e30a3c00782191282069c2c0827f0a46099c11782310442142410b83d9070e1e144ce812300e2081c1d58711247e0a042bf865306ee219c45081f706ea1b4c67f437789e2153a1bac66703ee38ac64d427f93620ba41758a9682470a3c2c08977083a132c4c8407184320c4418e83d90792150413f827d06ea0ddc2bf8715164201c4091845f0a06475a0d3c1a7001e099c18f831d044a0a3c34f944f0d9a250c1d5923f131310b423a4943857e08bc118831f04320c441ec83c9041a09fc13e837506ee07bc2bf87bd0e2a03bc32e469f834e003c133822f0462142418f828f04322504188831d044a0f641b2841d02b649bc27e878502461c5413e83c9040e06da091c01f02464e1c07b82550ca61a7a2f5d3bb21e10d964a182a11ee63ce425f8f6c834f003c13382bf045e08c418f828f0432250410b831d07b236fc1b287150bd6) (ReplayFast.packedGroup 6 0xb5414a80f100b2003c2c992030742004ca9a92852bd90b5614780f11cbd0a561478b8d01e301642ed80f0852336d4130831d119e0b2a142cdb5050909fe4f388ac81e30a3c00780f100b236d4130827f052a022416581d9111e1e041638269063a233c1db83a105aa10e414842d5801e0e1c16a82ed27962aa458f8b2715f2028c4b042d5941227c4501942d13f50a561db86aa84ff01641478db5001e0c74078808904c20b2c467897704fe0a54148427f933a0a3c2c080591b6a003c18e808904c20b2c4678977019e0e1c35585b5078a04ac13f841d28e903c602c8d8705aa0a3ca1080f11af60f24a74800f063a0a4427182a085ab0a3ca1080f100b2175ca74828f28421e0c007831f2a26299c150809309c61b2ca6b875f0bee1ef2078c28f284203c4007831d05aa056a078c3c901e20a3ca10800f063a0a4416ac4e305a70edc150c28f2842003c1d083b90b620a842ae828f2842003c1c383b7074216c416a85ff0a160b4c34c816716b103c633180f1052b10e402c40f1801e03c41e48285863a056a078c05904c20a3ca10800f01e200ec14240f1851e5084007831d062203c41fc834d05290a4614884ca8de7553c3938e5f07a6553c48a92768da72b846318c6c8d6f2f0c36d8be88d3f164c8fa469998d631cc3138b588caf1dcc35a429189160a8414846439336406a2dac261251a1c521c2c75f0ea21b2a1bac6ef0de61f9a149c6ef070908ce3ab8232850f4cfc22342338bee26e2038c6f52781016602c8233001e10ec369405980b20a3c5c6807100b2003c1dc8d28850b472c04883a5050901c611980591a52198c03f83c9050e003c038825f063e0c441fc8295069a10ec1ba407180b208cc694807d00fe003c14785b504be0c7c18883f900b2198c1e4855d050e0a541a6866700e10a1e007828707720a4a143c233001e10ec36980590cc60a3c007846904661094236843b08620b3c03f83c900ee55a4a658d290bf20edc1d085b1136e376414a8247069a0a1c18e831f12b116d68e5809107560a1216ac2d514da0b4c62c42d585da0b545264295a88e0a522aed3e905da0b5452d42338526003c1db8293001e0ee411943c9a6f20bb416a89f685d73e7c3538fa2852b298c1698c528467016416782eb0526003c1d08219042e0c4418e8267063e0a540b495a923da08cc11a8663136e16c42fc82a108320f242318457085a3e744d9837509162a921e4c50308810a5602c82cf0526099c110800f063a0e841478dab0aba0a5421686d302b60f243314295801e0a4c02c831f063a0e84175844109c616c415082951e6e3d642608f608b63003c1c385b10a160b4c6358c7316b2144462c45b1801e0e1c17682d5141e296c526851114a90bae14982eb001e0164167831f0b62119c1338233046a0c44ad491ed0a0648ca2d8c7830ec90bae233829305d60a3c007805905260b3c22e846b063e02741c383a1076e544c1338019044236ac12384410aea138c2d88663079249d495887690e9a50c42da850b05a631ac5ac8af718cd16d617682d514aa259c0fc8a0e8b631e0c2da43c9879226541698c6b18a650ac57143c985da0b5452a89f72856292a1b2c25704963b72189d29312090a4e02c8d2881e348bc14a897880b30a3c078836500b20a4c0444059851e03c402c8365001e0b1c9578c81062256a2175c3b9001d01661b280f1052603c414780890e7a07640f3805906ca003c447874f28090166147805901e20d946bd808902aa1cf202bc3d9058e1cf402b83e085cf532cab4865685cb015c122405981e20d9402c829387d60764162873d0b6218b446b944a80b30a3c007805901e20d9404482c70e7a08848d480570772091471894cb05ce0c7418f83b705ca0a3c0208e310d3e0bac14a82932a810b9e078828f01121cf402c82c700ae09142b591f485cb0b94173899481e30a3c1b28313079235ec10580890c8656a4447874f25de0afc1eb809701e201ec3e6464386260a3c1b283c91af6022402c800f00f64abc10f83a12b260b2a189c365001e0f2432195a9062655aa321c365079235ec02c828f0112003c18e81550742383c1658125048a15ac2b98def043d17ae27e95228793003c1b283c90bd61e0c99183150ec917ae1e4836504d20164007828f1c620ee41db86b7051e24f434c82e505ce2814a3184cd10ca200c19a930d14d90f261b2826900b2003c1dc86b7076e0a3c49e800f070e0f2417282e7140a298c1a48ca528c50f2632185eb07911b4e18f86cc8bd70a3c49e800f070e03fc1d087f5014617aa34fc00f051e38c41dc86998c860f2435b800f070e0a3c49e84cd10ca200c1d0930d27420bb4511464393e60bb455f45538aa627ca2f5ca0b285a288a2a9c34514410fbe1a28bbe87c30fd412243a7874e051c43443c9945a0bb45f2436580b239fa174c07f02a90b4625e87b4844b1ed42609250837703dc01241b396421a642bf41ab837613cc2748cac81e714ac65840ef8a4a237a05dc1ff13f901c6839829521fd0166147807101de02ec112800f063a0c4410c82172b1a250418f8509058e1cf41108231045e233c34f86cd00b2003c18f86cd09c60c74467897703b207841e2827f075613ec4ce80f3036e10b44ce81ff2886219c450853b05d20baa079c00f078a09fc1d581b308ce07fca2188671142)) (q (ReplayFast.packedGroup 6 0xe3e0118531071d27fe90688ef06f9190e3218764939715e44e549ef83163d1a01ac035034a066c00349ed89f637624cdc1df133527ae0be852084671d7c1194931aa8a140a3dad2ad0692303a168c9af1262521a112c2250f6a12fc16849e98b2a1d4c38b861a93cf18e48a649e5854a0a7a4ecc82528cd27463bf86c8939f2ac455f43e18c32011436e405380a633ac2a683e0939b1e0c6e249b58efe1cda4d6c34f06862bca4cfc12d162924967ce818720210fe63ae83f90e9e0c441f243ef87de16d23e6c27713591eae1e185e88eab1a4c37f46cb8eaa1b2a285c69b25d9013e21d804e87e71c240c694e0836306c455f89b517a506c69fd9536809f06c421e804f299a1e0c1f595f7269248b41f981d900a30b2c5c6404f83621eac01b843d00c225044d08c810102273402887cd076a0f9414f87690e9e26f4027833f13b22ac4ada89cf273e142a3e6c0450f9a2e323d5c1b1084a01843d583b507ca00dc640874f0ea225044d08a8110aa1d7449247ab801e4c2c4ce8dd929361eac71841b193a206c421e8045299a1d7c4cf80612302562c6408051139a0cfc451907d13b1267e4e8843d299a1d7c01b84251282005c8c08a81133d274601b89d093c7235c1c247558eaa300c1a48aca93c32784a528b1e93c313a466949dd802e13cc4ee89df8e4a26a617989a893bb569c75649db8cea1cea4eccbbb17ca4e7c55f47ab801e1eaa4ebc80d112927565c683b500391eae17985c113ea290c3d58a3683cb15d40f249d3894645e2460cab9176a0d145e545e5871a2f0a0d8c5e5118257dc0d849d1928226843e6801c939f4c1ca1b8bb693530bc453b41b1855200dc4d441ab802e06c40d584f32ab109e607a8cef04f20092460c5e5087610f472f83eb2a8e1b340ec94cb171a19bc46049cb8ade186a4d5c9cb1655179621e8425135652d41da83e303ae07541f287510e9a1d3c1dd9485134225042fc806124c600dc2cb8c8111c221543ae8383137a17942708503162a27344df95b515624e7c597846919a92736a5b94aa924b26f44928bdc937b26f44dd450b9392142a4e5cb9b174214445c849c985c22e8a4adca1912b60e4c53649c5938a0b6c1798a5a938b2a5c16c8c72937f2ce45f68be50a222f124dec9bd05b60bcc52c49bd98e20b6454a4925924a0b6c1798a5514964e7c4fb4925a7620b6449249bb975a2faa26cc67b1a4a13624dbc6e3059526d61a98bea93634e34385457183e603fc29b8570935b08e42bf49ab806e351c4d4cc81258e00724d1c9b90eb9267e8e6899f1505268600a9260933f0bcc5ee499da3e231223cbc8630f2e36624cdc1d70369038e30980e2901f14ac4074997801e46d23fdc4b913750ece3bb83b28adb15b43fd4915801e4fb217bc00f05ed1bbe377891493230a9c533498d83f24862470c2a911c125e6093934087eb08841fa49778a8e4da24b3c02b1f9d21862a288608e931dcc3a440df879e037a4acc0372b7925463b99556928b0e4c9b14045801e01124a1c35514f5250600992368c8712bc32147658eca266cacc4765a292453c25f8ff68c8712d432146518ca21d92496c68f06790ab6156892c85a3129c1689146884f109ca98493f86a62cca156c2ad069e0d5465c492d97a22f9c1a98abc92473ca412d91828d2b3c3c12d912889b31a5426c491fa06e093477e4793869e22ec3c94915860e0dfa485cd11265a1f3a482ceff04b643d247fcb7306962d6a47ed0c704b63bca46ad02f049e431a442c8d51109237e5e08bb1068e2f1a2dac5b516111e4e1a7879315f90fbe1f78ac28feb15743fa48d5a9760e641c58bc8910b2cf45988b328fff0c141be47f597d22af45e89491166d1f9e3b88b1b113d19a633484dc844b494411292a50f691e8e33484d500bd1e4e1c580f0836706cc12a4511872614423b2c64f01ed0a8612082a1047d1d561a78343158d1d2e1c98c128e730e2c3aa46f58eb21ce2087c107021e0092256c4c1095a440a086c10d020a0092379d47118520d0c60746cb97262abc1a28b8e87eb076c1fa46ab8a5630f234ccf07217a04ec7f2466383be026c34745b597ae0d2464145b18ede4aca2aecabd17a20d145dc440585fe4bda1e4c5330a622cf21cdc5a90cf50e5e9258520872b2cec597834716650e3e2928b7e871315ac2b98ce5043d0cbe3c9958485a715ac2ba867a859f0d541a78b72822f1a1c012832f02b10226044811716c20e445ba42ada9322c0a150c56b1ba50a465df8bd7068e2fba08bc389072e2daa078c8bb155902261ca839b071e326202cd4f3048d003e08b8089051e003c02c80f10de639fc1678783111e076439e83b92ad1045e044828f001e01640788e7f0b1e0ab2044c059087a01642ed8059001e0a3c150811701120a42150c059051e508408b800f05420a12156c3b916390a766708c68822f01641478261022e176c04482c705390a8627182d3001d0a76147800f2842198c1e483b709ea0a8208bc0f1001e0c7402c8261051e163c5aa85ef163a0ab414e87270e621c7c6948977094215fc2ed808913260b2c2198405022d142e1aa834d1441122e4dc833c883b26e497b4377823236549de42d583ce0764467843f02b10a56245837681e30b5420e80f1051e003c02c829509971e0c901888f074205a400981d925564c0a20ec28f0112) (q (ReplayFast.packedGroup 6 0x2ee41a68abc98d301144d394209457160451584f518cf2b2c17a8ad48d131a2412a4c65808a0b1ca104c639486310c17a8c24951b07fc54642c3858651ea62fc22d271d31762ba86972471316e2bd8c518dc61cf2627d38d046e1d7c3ae4c4185c229a2472c07b11c92f863a7876297ab4a140f286de977b0f640758887250a1b441644bb78cce4602252c4a524412ed609389b90e7d2ebe2128dd8975b43e487686a521e918f63b9863c974f0d441a58a5e974751745464b2ba37604440738b2a972f05c404d4b9585ea2cca4ffc6ef13fe08f42bf4b93965256ac5f64a899ace05d454544c78a62131a077c0ef15110a4e36f82c503c20a4a00ac015061d2cae3c28503165613825c5c17d11a52e0613a8b808cd333848dd86688da71b4c48382e10c752e264e28baf17da0b845194ae5a5d2494a186c6df061a2e0256fca0505b627da369c6d317122b7c5724b898da6318c632427f84fe226a5c3c2cb110e4bc25c2cb59141e0b6c50c4b83831206347f74b7b840651bc74c886911521ac43428b7a970315ec1624b5985e62d62591c6951d7e096c5914b7f965e2a6ca158b3696fb2fbc5f3853516752a4e8d482d30cf6140c692860b0c961382544ca930a562a224e4c9c917752d665ac82d916712b7e27584f715bd2dee64382e118a11ac63ba86b0942f0bcc16c8c6a9137295454786231135284650b89f10c4a284230aced101ae3d122e3cecd01ae171a199c3330c292dd6005896696e708c4160892896db298459848cd815e02d4103810311992dae62d8add16d6465a545d24f1ace15d447b4a139516221459482f314252daea158c4e96cb26a4ad34b63842a00724ccc2c503c2079c4cc4b6183c207640da40eb858e1b7c162875f0eb215ec075945081e7008c1c780f3142e0bd45c04b138af61cf2359c08712cd09fe359827f151a155c587874916252c9e311887c823b1d4408e41938e9e064a548cb27141529860d2819b03dd226e5308a2d11362a425aacb6116a92c8e80c81871f49274e329924e830b3c8c7788f0f1dd209c47904133826606120e0c1c1225912967938f17094a3c72099c13313a612ec59149d38266274c8a74b6196c212bc258910c96c3449c25d910496bf1d3c59545e597d217945e84185a2e606148a9849d22f92d56890912d096a441a5a5c1750a3503ce0798cba967b2e142958b7a966b1bbc1be86e314a51d262e0874896630044a864b2b8eae1d7c0d94b2794660e4c51147638eae1d7c3b181b29647129489f48bd917a33ba555c35115552aa617f84050eae0dfa498c93123d9181655486049213455c951900b09523fea47fc3a123d51a262f9837912121a2222ac015003e115410f48d38fbe14822e3c5c711a652c47c8439591fe0e52590c537166d23fe47f835106862d7a58fc80f29d52c6e36d86be96331aa43568fac962329f429a8a14872f0e5c2a04b0981ae474a580cef301ae3d92357c7750d5d2bde57b8af895ff1b1c39a4af987822be257ec25704963b6a57bc10b15ed2bee4dc92ee95f3042c4644af7816a02bc57ac68724a91d9e04a876695e7005472d4af1816e02c43434aeb829a18749af482386922d6a12ec25d10452a0e8f18f6a9287250c541471b8e3609aa574cad91a3a30aa560cac113e91c1ea0a90ff0e0e43da563cac715a52b6e56d834f069231d256dcaf506862ba2567ca33144a0e345114ac7984a0d146054ac19b3a28ea2a9c55314492aee5168a0b146614445114ab9944a496c5164ab1944a28b4ad78a32955b27d45238a4314ba28da554d1fb0801198e0f3866295432cec1a68b2e886710cc2d48324882b10542814a8d840607e44f848a5914a1aba478c53511e126b681294e6928726b41a78942935b27f41a88a068d731a1c35c48bb86ca247a3dacef501ae3d9a379cb6f064903c645d80f116120e2c57e46cb807a52ba2dac6f3293d0fbe2da89ad07dd0bb61768a3089a704a46ec94f30489132e0ec92c4859b5604518425184a2397a140c28105990946128820b02ba04948f0815b0996010401e821f0ad648ca265c2511c52056a128c00f09961b2c3da825117362abc5ce87791cbe1b340ff86751742510c43488530a62197c9a494e90f062e3c59586cf0eb6046407f867d172e131c93284d284a31ed436584cb04a2570c10f80110d9a010422092c90b6e559c91947b58f6a2a3254cc04108812a360078b9d17361b2c2658a1d29ca219441f80410882101c6c68b948f6b132c365800f29461ed417989f506aa291a3dacad506aa3122365c4cb001e2a3454c86cd0baa1ed4020956708821b2c8d493f8951b132c0078a990f062a343674a99801e52b44ce82f314552a5e12c8f2a952b4c6c4c64a8d8d221752265d2030026164c5468b8d1cbe132caaa4a8daa6a07949428b8d1cbe1b7c9f9829e945728ac52147b5973613cc557425d8f6a2b5c1a58ac684a726e419f4251a412094412e8edc84a3094c1288f2a84bb09741289054950727cc5188353144929be2d6924494b7296c2204a6794ce46a42204a67a3da375252dc5b7246529661a58aee867726e419d4069805601a24f6c02b00623b22247c9ed091d294e0f082cc947b07d45014a2b948e13dc4fa436386c63dca247d1a90c16123a50dc4651e0504c6a8c823f264a090409894f287030dfc1c0827d11dd) (ReplayFast.packedGroup 6 0x2ffc59f8bf30a222fe20e0c3c916422fa2079c2b10c3203ca0c2c66d0f7a1952079c465038203cc33786110a5e165446b95f70646086c10a82b306320aa411e818507b21b7c371826d04760b2440881db0a0228aa0edc5f9009e4b24271846903b6013c509801704821a620edc04f1226076a120c8fd0d2a095c12c8ed2847b116c3314185842a03cc08ed5f7003903ce232821503820b4c93b85951a4a19ec191821b06320aa4079811d003a2664abb8901137e11049df958a823b03cc15481c10b2a19ec377864b042a0b4c93b8d2506460acc18c86110cbe0a3c2fc83bb27b20f8c44d85f103aa075c62e824108d2146c26e845b162a047411e89ef049e26f4adf818516f62a42079c43b07f20aa40e085950cf61bbc10a82d31a4a0c8c10d82b30632184400e899908d2116c6538663152613f450992770bf203cc34a831287f307042ca867b0c9634949ec83e306cb140c0eb940884ff046419b42718be2007208ec15b07ca0f8c08e87690e9a075428f86d3171209fc55d82712b7d09fe4de836507f209fa138c8f106fd08f62fc83e307ca1d3428c81d50b2a0a3c154831904365484331889b030a08f458088fd18f2282a0c2c9bd17120614552835511e231b20c2c18504ae273c55d813b0c2908f644d83e50e9a1464138865b09ae1fe411e841c8cb724147b680d7157506ee3e581ba8c2f1dac4c741c18c320702252c37d193e23ba189c31303b510765bf8b3a83b72aec44281da86e3059c1b8437f9e52035c7ce41db86fe3c3a0e0c46511c207040ed865b27b2085430b8611083a056c03d894b064910769ec803d062e10745de801c83b710ec10a81c10cb613f421c88e108da11a430b861103b60c94112c4950449076e9ec84e301f200f418b815115f2041420e8a670aea1bbc2528221048a076c20f81612302284c1ca8b0111fa2ae21cac92f25420e52533cc5b00390dfe06b8f7c838318640e082150552165c10d837f0d9a10bc19295551297007407a81ce86ff0704234832509f6125421682248383070436685cf0b1e0e1410a9555007a0aa418b837f14de1296075801c86ff1a4c91c892d003e2c4a0e0c469042a140402784e32aaa10b421c8937289600f4154831706fe0074589801f0036041c0768755142612944a581c104b6244a515c1d903ce221c0ac42719dda3b9477d82711df1146e234845b0a3528465768c7c92270f243fa40f388b6244c07949efa24244642538fea92b3176c3664953849e367a321c4e30c8517c64ac804e8503033414042c38be20b0a056c12101591bee3b586fa8f4700443d145cd8a8a173249dc93b12a5263e27792e286f7025c1bd4977879e25da46ad48911a924be64594948de700ac4c7438f871e2cf2334c6f30136013c128865b8552119404d846908b6196c1f183e51ebe07543a7874d0a3e24bc01e86691ace04ca497c65b01361bcc44d8469064a24bc099465b81361bcc027861708d2196c01e8317003a2f5453380ea8cb7086c32d49bfa43a1b42497c4952a3222f2379c46508d2026c49782150b2e54041f186f31396186ca6281d50bda147c24881328de7165ca8083e307ca272c30d94c503aa075c3a785ed09ba147c93486f2925f026c10a8217001e50844978c81045a28ac236884715062ab24adcdd504cd24c62c788da8adf2a242b7924e925f0114a1082cb058e21544d381e1272a238245acc2b1c82312a44dc3e52b4a0f8a11ec3f9142104761f283e30e9a07549e840ef869a273a04dc11d01de11a421d843908b611b411e809b04921b2c49e87b596463afc12d8b8313de3dfa04dc4e301362e34a42800f0bf223844d58749866a0b9a04dc00f0b2e17e4a4283e5042e0f8c47094c529961d3c0ea81d912a6026c28f84170e261d8c24c8aad0e921ed45fc82e118851ed600793b70a22468c564834d18011d266228511183508f6236845b09c617e430c821505520f941f187690e9e1d343a881d503ae07649e8809b0e7a1ed45c489bd170a08f41fc8adf12b60d543a4928911350fe616c82f3142e314c3128ae2847b086c1fc86ff286608f445a47b5842a186427185f9157626fc1708b892b7e2cb42888ba48ec7003c5ff8a4905c2312a344caa115350476210811d1cbe119410d82a90c22186408e859701de11a432d801d07b22caa331c9b90cc5196e192801d044a03d607a865b18b50476236811c89af31e40c6818b1e71048e16589a703c2493208ec469085a10ec10a811d0a0647b43b1411d88d210b421d84210872116c10b8597042a140c18b8267023a048c112860d0cb62dac2bf411d8d3a24c46d4811c846b303417a8c02824708840ed85030f0a089426b88bd0c621a2208ec235136503beac6811d01de397a08ec46d08ca140c23481bd062e47b42cb810723324db40778123082e047442a8c810ec7003c4238aad287a468c25d87b4882f532c4e5800882475084077d58d042a02e430b86110c32140c3c2876308d224bc9b691992342041c1548317009e47b422d8b97004a105c02f801d18b608ec09188a3002e460407786671652323c5f6862519c503be87c8f731e0a035c0774499967e47945a741b9801e2cfc1708b4e82df06e40b78175093131e67e890c503123d9263bc0e709c12dae110823504622daa331c663067931ce5a28b4f18e30bd45064c6d97ce)))) (q (q (ReplayFast.packedGroup 6 0xfa2355c23312590f4e1ec83d3121a0072314c7072196431438190c88c3b23ac3558c468bd314040ad820702b201ec34385b91af6513c72f45b9878249fa2d5c2070a02042c0ac8af1273911863e7808727d510560b9820707565734230939c872b178c90281e886170f3c1e58c0284ab07e429a84eb1ab1090e1aa84e317ba13dca8c8c6c841b0f3445941ef99e226e20a8c00b008609bc15b824281cf0c8c18e8e5f0d3a095415486dd003a00f418b821d02a2083442a80e7237609dc598827503de15fc18585ab09c20cec29788a30a0610bc4d6430b803a397c34e825504ee0874191803d063a0c5c0a88b3104ea46ec0f7857f05521b74106833b0bd216e44518415083626b2106c255007a0c8c00e831d19c22cc48dd95ad0dba1bfc08880e901ce0f648d482bf09c2083212ac3231cbe0c74ad6873b08d60ad20f7c6e50616249439a82a900ad054637191bb0c51053699c88aa80bf041472f801d062e0c7401e832301e6017c91186cd118646044958a130e76259c5c3870b08c61b4202fc42d02a20534ac8810b06460c7418b8501003a0f6444381ef02c203cc30e810d230213f407c842100be08dc12a874f0eae1d7c36e88ab13a6284c1ca87f884ab56440858323063a05340a88501003a03cc1ec861d021a221c210805f047607bc08282550e7614e4199818084ab00741ec82b7062e087418e878504aa0ad40bc846b08ba284c47e81c120f24454883912b132e44a247ec8fd06f7096412b8f1084ab0dec12a461d8c3a1d9cab249bf81e6253633a894d0bd122ce37085451165175e2eb85e8934f07640f381589317012ca7e493d82a22baa45ac69313a121ee10e821b04ea0c2c3e647eb94ba2b523dac00f116917c612c85f08e93162c30246f38c72160c00786f30abe18122f8c00f1bd510763c08e5e85cf532c0228b8d1cbe0b9c9ec83a1134e55bc36585970be2383a173cb8d1cbe10743a4954f001e563424c846908da532c4e5804f0d96165c47087b500120b9c18881d903ce51da3a4c3eb03b2165c20b44458872094220ec00f1742397c3a48b910db628742fc8b9b0fd6080c24c8209083a262c975441d88d211b420e83b708891fae0078ba10f8e2e6a3a4c7eb0e922e323f5c9cb299626942ca83a127b2555433447c78db60e4cadb47a3806200bc7a54737842a013a2ebc77f0ba2175c57f471fa66213dc9a646dd8e9e4fc21e3c3c713d11a761e380b929920c8c4f4437982a6013a189c21511450b0e49b87328527021c667427d8626003c52341df837a1c7c24c407380e601144d3409b8872099a039c59700e60c441d688e1052501ce039803d0b2e026c59a8325163a19c43718122813701cc10b8037007a165c12881df04fa0c6418386df163a0de44da809a84fb0f6413e83070dc61b7c2f78b1d0dba23645af850284fb2cd4192872b1639077e467926f185e26da039c59707b252bc186827d0d3a1d7c3a887590dc64f541618671060e0eb439b865d1a6a0e04a8f81df064a359c5b680730f46488a34ec597061a21540bb89bf1a6a2382276c7c704a112665a68499153a283410184ed09c613c42728b51169210242038b47018a1a745a986f125a218845a7469d8d220bea276cb4f0907126454e8a0d09060bd41f38b44890721ec5a08499153a28342418b490d3a24f43f581b8890713b45a88683127a21ec5a08b53141a080ca1388650ef2150c2418335108228f45a1487b96a613b45a88a0d0406509c43488a914ee21ea51eca3d26fd29de1c38a0d0406199ca0183b30db62d141d08b4290f7126454e866707664f645a244ed89322a746bd84828933011449e8a7716a213b43499351093113b65a78a0d168213b417a8b4489db24f453b8b510bb62d345a7887b16a61dbc0ff85430f061d6c5a484ed0d16509c4328e2516864ecc5a34a77969a24f453b8a5d168129de49e8b4f141a0bd45a28841037121eea428c7290bf2564428c04f04a1120e6388b4483971a0c36c848327922144429885f10f6072c9674a6792b2094251ec623167d25363e1894c832f0e140cb49178d22245a3c5c78b15a51b0e8d290d521d21274876420d841a1b0a37ac7510de9289e333934d288527be384860893d314fc0de49999332289c8af49e78a7e1cea492c74f16cd1c7e38f93b912491c7e7f58f7b031244821e4c7270e3e0f224dfc01f060a370a421c843184d1d2e3a58c2a933316842d290548a0f141c3f7498f891a487a4b3c7510eb21cd2140c2650502235a285c3390a164bda4a5c58b12cd244ea6780f6920b242412d8ecc8f5718643d549019e1612a478348f1810e53fa477d54523d91bc637885330a622d4a309c6750c261bba3fcd0c1219612a485e46f1988e14dc5a6400d9db63c54779800d1ddd1bbe36389b48da72f842704631854e115212ac63104a91a664f3914a82f347140bc4695856252ba336c7570e9a27a228cc6ad19950a2e9e9923f05161bc428c41798dde15fa05dc1790175146e0bc851b03f629da331ce571741196e5d1945d157918560f98a3c8a3f2f145d282e11445146e0bc80bb160510765cc8b9b0a4e2e821fdca8d162d0fe6022955f28410f2630681b28627003c8e48c4885932c4ca10426d9842300c61183fb182502ee10180ba84830b2c0678381134d08f651c8a431476292445f8a4683b7) (q (ReplayFast.packedGroup 6 0x20943d780491e76035c0f1800b0f3a095c7e840498f463fc42c5886f104a1e94015800f103a46f441091f900d205447d9824d009201b43d98fd082a31e8c7f8869f04c216b41538fbf0bc607a40a88fd105e61ecc03640698f463fc42c5886f104a1e9440e91bd001e146c7df85e30d563ecc13085ad087205447f5806902823f42355c0490d55146e3d18ff10b1621bc41287a5054e1a7c7e8843908463ecc28d86b88f6710e44ba47a388ca3f947e8800f01e611b479d802f0f463b2c12b80d703423fbc21c815b12ea27d23d1cdb5084a10eca5a8fef1fce3fac12485a11205149ea098526861b09cc186437d87a22c9a0a6c27306fa07840a6479f887a25b234fc2610d3d1e6e353808e8d631a1435847238a0a382a38cc7190e460fd23cccb7105de28623c9c4d51bf91d46037879f03c51cd62ef826e8e1b09a415a470788723882335c4eb297115862b0866a8e0b118c88446f588c63df2379c63901ae242a372d129231e1c148c646898d123dea36ecf0d1e5e1c1479644ad895a447a35ccf570d5709343ce45dd8bba1aac16d8a550c4a292a355ca630c4a2a3a2eeca1705b20bcc2ee46899f461c147d046158eca1fec32184bd2309184e523821514611816352918086bf0d7c14c45f58976023a2f8c46b1fd9105615385f51b1210544c845dd9756189462945d98c26276a2e2ca2b059515862b085c48baf03cca5a45cd976e2e4a195c675065516c62c587ce8a4f161c6d2451b8056368226bc5db0f31032e29880ca82ef05dc3ff40bb8176146a252c1f90c2908fe12285750ad6314411f40ad815a4f3a247c4e3133d0f661ec8b7288e70f6c3c944718ede17321fbc24916b10dde1a6837687e713ec2474053a7ba014a1b3c2a307e50cb63bc87d88577059c3b683d1239e0aeca16432b8786175a172c6930e25032e0ff84f301950b262ec88da84e3135c63c8f6d030e3f72075c26704a1026649c847316c1023e04c808f204209c480f80eb059109c621e8ed704e2095c7f14271887a3b5c00780eb1ffe023c810858b04e23d2c06b82e484e3164c007832b01d63ffc04790210b16100441288210f4a47e413891f523fe0abc7e38ff30bc627bc235901a84e310f476b8271202e0cac1308fbb1b423f8a195c0eb1ffe00ac04cc0991dad09c621d8ed701d63ffc04790210872065c80f408f81e6026476b846d1e96035c7f18257001e2874047901f01323b5c7f18257001e03ac7ff846d1e96035c0d0c58705c903ae21780eb0342119c7a541a1a03e09c431c858301ae009c007890b03410b965ba8ea08593065c7ff40eb88623b5a04cc037087a407c0758099295e40842f88fe2844f10ec515409981d60114007825f1f7602647e382c705722fec21e901f0c724084218843b08d2190c80b4099887a407c12f8fbb0b463f8c12480eb001e01fc15890210b0618e47328ad510fe222444187e90fc647e43e7900501320adc113834505ed0ac612f88e100e65214a10427188ca4082075c0eb08623ffa0d0c4572009041e2ce827081d7003c21e901f0b0e03ac8108639020e1e8c15782a71fe63f1c0f4888b237a1fa44408953056e3eec12f8c812b220072083c43d203e03ac81086390b0e003c20086051042178c2f091f91f8e401430382a51fe61c2422c901a81d710f480f8587001e0aa415882b31f8e3fcc7a58085199e0634234901a811f10e421e8ed7202e3f8c03084e302b6176c124842f08463ffc801802b28021e6c41382611f76003c3c784c92615023636c85270b61017e0de849880b3079c19e82e480730f4c01c805f020e2bcc02c893d02210166233805f020e4d7c67081a103ae023401c808f07a6152c128831713221ecc075826114b61ecc57991ed00b2011458940599b560162075c05f020e4d7c67081a10416023401c808f07a6152c128821913220c8c075942083430c741f1805f020e00e44c88af3008a0b22097c12f0671041e02f810703335634a10410780be06841e98199020e0c5c18e8039065602c4012432b883e1c3494d885480bf085410e831700be0a9c159803908ba02cc3554243a50a54d419d41af927e2cea073d1c513fe212a02fc31700be0c8c15382b3055e039cac695f7290a0fdc44d83e50ea202745c481af08d618a20d7c9bd035e090c1aa8adf06960bcc57742438d120e4c28f41af937a013c0d786a9048623f45378afc84871a2428f89612b7d06be4de8f1504ae1a2428f89cf2b7e090c3b040e7862e017c0278323054e0acc157803901f202e40738b63002e12945098b930bba06bc8998f150282095cabf93f70c7210e489841af807203e40d7832d06ce46ec233832a86cf1c0c25d846722150cb68558703214d06be07c852308e206bc19590a10952428a195c01727be1ae42a993f711820bd43b685490c4203145d98bc116660f3c195832d0db6495c1b389448d73095c48045dd8c5211c40d787f88b672724510419780561bca02fc3170dba00e402f8593020a065c2ee80b30d7210e4265419780be108c36e805f054e0c8c2c985010566488c0cb94d7081211742fb87bd0a5e19742358a8a80bf0c8c2d986e507a61b7415793d916c6221c0e6819900bd129625280cf02991b9636e82af27b20c8c15382b32446132c1be8b6323021cf449580b912ce284a36ec0b300ea04321f4d32f0dea) (ReplayFast.packedGroup 6 0xd621585890ac60a3c2a48547006a38b401787d1242a543c726881d1042399c41391f90816157c2b387d8806b163421585890a8e150c0378cfb084a10ec70a8e211b361a94416882710b221fc27c8cf3097212c409b82490069172625884591c4d01be03795611c2901be215825b0a8e150c2108e210d4a37740a084f910b61e940374563886e158c2e4842d0872108421d8e331c2a38b4ab08cfa8b93158c21b842b0b923a3c719841b085e394c7528d9b0b0a1a94413887f19e6092402045c98ac615242a385c90fc61f9c21784311c9a344c025840d105620dc22684571ccd1f9e3f185490a8e3854716843d19f6009c025840d10621e9467d8e211bba094412494008fc7106c2118e2c8b93158c21587e30b92106c2128cfb0962389c22c80271c3615243db45c98856158c3f185c91c2a10ac25884631c8d17263f186a50b12151c2a18d9b0b4220b4413885910fe13e42e484b9096204dc12487e7086200d66b78e27006a498a3f3c2490b762a623f1ce21083610c472187b3aac234222b1c58d0ac51d9e3b392148b1b1f44215858d2a1e10dc3d98e6b0976116474d47b38b1a543c0179215103a209c6cd8e3f08b212ec72345638fa200bc21b87b3087210ec7268ea51a2648542b187a28f6710ac2c6950f0f651f46215858d2a1e10843e847d988b23a5a3e8c42b0f6712d43d984591cc11ece25a9510873f0f741cf47678ac6366a239c4bb09823612215c42b1d5e10de2a48543001e03cc616442b88e610ac2128d1e885711cc2158e6f08ae38e40cb87b288571784007842b1c72119c6aa950b010e20f48e087af1116078c48a84371a3d10ae00784732a161d9c8e08639103a3aac46e842b1a3d1ede0078b088ecf542c8db85b088e711cc72c47538b0603848f7447388e6347c3a98827103a10c471c876728ce35523b3c4731a3e00e40478767103a209c3a9cd9b0ea51d9e018921488e715242a3804b081a209c40e88dd0ece11cc6aa47678a92151c025840d104e20744158837004e113473792150ecd1ece2118eaa8f4715242a395068ecf115c71c4753887a3aaa239c4671c71040e20091e72a15015603d8075020601521bec8d9023d03c60788473104506d62c58b750f390426084814b06f904960858e07024a489c10383c1119a06d23a5c3c3277e2aa413d84048be717cc13547398752578238dc0450e7a508236bc61929810fa60b3836c87a70f4c1f446bd87a61d9a1e4c3d307911ae61e98b6c8d3f0f4c530469587a61c6a0cfc3d3033d10ce1e98432806b0f4c01a466d87a619b21f0c3d307c106ce1e981b287370f4c1cd411787a6045a0e6c3d30399194e1e989268c830f4c494441f87a6107a003c3d3000d16be1e985ae84d70f4c135460587a61d4a24bc3d3092d17d61e986bc8be30f4c32945a987a616a22a5c3d30a9510a61e984288b2305cca90438f87a60b042c8402380460e3a2ebc2f90cbe03e419245bf8a6a07e46f991e92655128625e85f481c70f4c0714089811212822cec25f00e507f60fe8d5289df042c6d844a189321ce43a544358c5a278a073c2a7055e086c10e82ff01cd0fbe1f7839315b62212125c25704963b1a0f9c1f328490a8e277882e8027004c1514415a81e0ecc17c865f06490fd633886790afd0e562ed875a86fb0f4c103891c8547007c5c042798d020a6a108c3a92629077629a81dc83d313dc4c688691152188c41988650a6a150c3b9834d0fee1a1408c942b28364dfc8d8837d08ee168c2df86d70c81054e1a287e682a30f4c25083f504cd041e21d8158820313f424a40e183d210c40f481070492013c151824b209203847dc81530646415425a905c81c3041c12481e90bae0844151824b2092162c0a88f53005e100441287b7103a46f401b804f095641441ca9591043a01d416b81e9006e09240278137056e15b46f48afb204e09e4152902d11aa03840c38100872b558c260905c8547041c86b9589087607a2108d0fb0496416a0a8c1070492003c93980390422092c87d82a320de0ae47ef90d70062054422e90e485472644153824fab1a397a108c10703d240e4108843b296d084601c8fb9096e4122083c24903d2096412782110546138c7a680391f62041c25b9030820f013c2ce810723ee28ac16242a3849207a402782a30422093c12c800f1e9a40ec81b80390c723ec421a903100621d242f185e12046105481a42118422093c12c85f1072a40bc0c38fb08be308441278259049207a4027815327b240dc191903d0d9a18121cac3950546084404e824f04b209240f4804f27b240ec31c80750f32146e10387d0872b00dc0f442a38492175c0f4421183d2092410880370d2908461278259049207a4212800f063e40f481d90330c72084481182a500820c7481884c11f6108462d083f1063e40f42c28211063e40f418890290c8a0e520f4c1e905463b7c12593f8854709649fc41e984ae4fe2034c2a3100101260248fe500d210bc7f7406980923f9403484671e7501a60348ecb0f463fc42c1800f00923f9401384570de63fa2034c04908623f92024c0691e760124765843b1fd612bc2f8406980d23fbc3d18ff10c72012476584251fce168449082591fa105462c58d6110c501b68de87e912a501a6024843d1d9501263d18ff10092065c7f74049801e1e8c7f8858b10de))) (q (ReplayFast.packedGroup 6 0x4e940b888e4816302c41e2954906fa19a2058c3c513ce02441e280b1021627a2058c3c50b1e19a42e7853f0ddd02461e2927313cd01be058810e80871674a5a403f8c861d9430a84a1202100d63ba89f503fe04641a68035271229241df92cd093100d61a6811909ee07fc51d8035007e1eec4548145097e0eca01fca3b09ee21a42f34035869a046427b886d256a11dc1c3886901f21fcc454841480671a845564003801e078a000c0030846000401f84671c2a10ac6ba84bd0065000e01a831f0006010c04881871bf23774037849b1c4e062c0818473107a003c21b83dd101a35cca8e4103807e00d418f81871bf201bc24d8e270316377421580610276003c1ee8103054e0acc6dc8e330bc6160c31c87090c06275c1cf410389323d7c9358aca800700fc0018103085606dc6c041038936000420980010856108425e8d748123000c01f84671c4101be037803e808700fc2338e2c8007000c25b8001007e010c0c3842519f61f8c2398003027a151c2a1883910b213e43568ddc800700fc001806f88561272021c4671c29000e2158002806711ac7234003807e11ac0814001800200cc001844c806700040a98135080e00fc01a85490a8e00cc224843f1cf2362c327924f01da3764001806f081a102c6d680430b3e00941228247012201fc5899583008910fe6cd8003887e054c01f846b08ba000a224c43f02a600fc22481b7897a06da224c4b7087f00040c38e2d0946366a000c187000211cc41a88290911000601f845d08d6054c0008003800610fc7304003905620dc2a485450006156c224443f895e398a000c03f08ba15242a285470f461034205800b00021564200881d2382112c21e8d0482a7061c0a9843f19f61e8c251c82b106e11ce01f846d08ba11cc719443f82a6061c01f846d08ba38cc70d950b106a20a46cd843f1c59054e0a9882b104e20dc40e84a3086e12e4a8584a6897300d41918d8e894f00d425383231af1129e22e803e894715242a2958f0ab6162c2248437007e1174735418788ce00fa09ac03f08ce061c01f81350946129c29e449b88d600fa09ac49b030e388425c8135109220a43d1843b19f512e625c80348937061c01f849b08ce14f62358e268913366c2448e2c89730c6c6e444a3807e12762338d6e830f127401f84a3030e06de2358e84830f128c2558187026a21244148152830f00fc0c3846b006a0c6c6e84187807e11ac6c24153887610e42264103896e12bc6c2403f8a8a150c2a48cc502a606dc2348459085600fc08181871afa35e46c7849d2a1217846c091c10872222c48a8d8a830f054c0db846908b200fc1ff81031cfa12ac2c58e5c82a700d40db853908d211640a9803f0206158c25c853d030e12dc18f8e028a7b10ac01f81031af2363c2c5950e8973330c01a84fb0b3634920e2c5950e4218342d7857e836f06dc0a981030a92150c5bb80a314fd06de081803f036e054c21583ff0a92150c5bb8c2d076a35a40c3818d1b0906de2a48543198e157c53f41538a8615242a28cc50856054c22c845b198600fc01a81b7038a361425184af1afa360424687931aea12e421c8d8a838b150c2a48545198a330c01f8035097a12dc2558e751d0a12343c98e47087212e474b41b7885600fc6c784bd1d35054e2a285430a9233140ba8cc3085600fc1ff80350cbe1d1c0e2853d199214ec23a81bd290206dc2fc838716160824a8d8ca902a632122c2d2d919cd12e6081803f005e1d9a01fc103085612e401f85490a8a150c662817514fe14ec0db8cc70412157e17a8ca8807f35bc2a4854316ee00d40c381890a92150c7138df90e5e33242348e33198e29fc01f82f5185a0ed465444b98856118c25c8035063e06f225cc1030a92119422b84630972009c2af856303123a6c3db8e628ac715242a18b768abf12e422b8d792a1220d441487a3083635d225cc4b9086233b225cc46308623434259842d1a1112263d1843d19f511366cd87a31a25040e0818d2108570c8c01a41358c9203942444103885604d40818d45089a34dc25c84bd1a6112e62a4843119d2119422b8cf91aa234f441588372a151136210842b820635142598d408207040c2318d30820700c425b8d41020604d621c8d4a8207161c23484591aa2040c69e4035889a04d401a842b08c610b46a284b11a8111362338135806a10ac09a844d1a62389c25f80391add11cea858e1a889b04d401a842b097611cc01c8d44882710847234135806a10dc215846b08b235446988d3d0bc2542c8e0888b0982348418e88ed1a5901be2a48547082500fe2ff80a3151d00d621b8035007e38cc0378e8f08721634752406f896a10aa01fc4370856151c20d842f0862394c7528d190b0a04d46f840358ac60a3c2158035083610bc216843100de127c258803f08c639d2037ce430f663a2201fc549096212e4037803f089a20dc42b44b98a9234046898d0d1b36117c4158cd11a0900fe25884b90b1215242a38543004e01bc2268ca323a620d4333882909f2018c2068d75007e16242a485470a86113465191c10cce13e409b87a72376060c6cb406f88c6115c7314035885615242a38035087a108c037870719f63854025840d105620dc22685c91c3501be01a8423087210ac03784b51c8501be0179215103a209c2158035087a10e43d184b51a11) (q (ReplayFast.packedGroup 6 0x6842c5879d10de021c48f82f1104a438c47c85ad0f5e1164aaa83d3015243b44d48183162109e60308a831ed6065c8778085085e06867b5894b21a5065e0d090f104f2106c0cb90d284f3068487885bb00c24374220956123bd0686030846521a6068414782b31ed62a0c13c41a180c20944007824908ca434c2368f6b150606820c6c189031a010418e90c2838b19fc36a86610ed6024c72840f187de03c444241b384c20e7a091d2f315a903ae079825108ca165c2f78b1d01d61104498865303660e5447c8317024506ce07980eb08ca110412885d308d2264c09940eb81e60114236860d01e61094128842308ca165c23481c500de03ac4ad85b71b2208b40d983c90f0219a415c890f16aa2a9c0078499059a14cc1bf891921d90b365aa8b6909e22a9a0e2c66d0e4216a40e24029805a00a475c42b980fe488a14cc1550595023e1668ba7011d078e1238a6e83930dd42fa415386120c92084c16702a6201c1b740df879e0f2c1e68c74811f28c453d834314c901ae084851a80a3558487f4041808201442318fd280a3010402884691fc10146020805108d63ce2028c06b1fbe010400784591fae1784028406b805e010421e8ec900d610e4128828f242a20943d780d708b234447eb406b887a3b241308fb101ae1aaa028c02f0c721d22020c0411e720144035842f08ae3f5c7f0800f1fbe10c42c18ec9004e1bca035c46500a3010479c8fd3011e072476480d705723f7c028826101bd01460208f39001e023c0e48ec91fa6116c7eb808703c61ea43c480d7005e3ec4028806a811f3f4c7f0858b1fba010479c802f080220848fc808f087212bc7ed408f9fba003c7ef86390cb2181c0478709063e3f4206fc0f3006901067ee84671fa611b47f08299001e00d422e8fd70bc2037c764804126121c247e840df9b6a097c06f42998b160a3c22e80b91fae17844c882af1f7a3f44384829906be1fbc5bc850706ba3f2428289ed1fb233bc6ae843b175d0ae6007827984b606820e4c0f3039200d212ec4fd1265072612f8fb101e6010c03f8249084a10ec7ea8fdb03920ac47de41c9801e0ae441784e91589037e7ef84251faa16842188fd31fc2037c79c800f0c721d4c44191f90b6211747eb40df9fbe1684a33881f0f1a1d4a020c31f011e12ec2358fdc806b003c72f803500822e6c06f8e5f006a01043c182e7008a003c0e48b8f07d64c8caaa854d171a076410482f9070e0dcc39e8499172209a440441c9801e397c01a80411af62abc08c8e5f006a010400794852aaa1c041e68e5f006a01040078ba11af62abc0ff82e70ef2037ca748499131a059c3318393143a219496e80d30269037e72f80351af6013c2718250806b003c01a8a1d1736080c1738e310ee62e3472f804504f25394432880301be521419a958d17422e444d58499079a1b6c1c981c90c6a059c0b8867d0125037e173800f006a28745cd827929ca21a445487f310e221941018e310ee62e3415b8b8f079e1a141cb825d155e0b8c8d8939f277a503c08c86370b7a018c06a822927ae024c06f811f0fa60da4197439785ce003c01a8a1d173609e4a7288651c621dcc72f83e727b256345d083a1172226ac31a818684f3003c01a8b9b09e238c201ac2e7171a0adc7188e5f001e0bcc52184f10b820bcc0078279146e0d2c01a82e307ce22b4ac68a491066263424c4279801e23a43b99485066a56345248a391c9612640b3898d0ec2144431388650cc2199431a818704f250b2173c00f173a093e72f824f0742397c020800f18920b9c60693d92a023d7c6258499001e310c0fc877515aa47c41d342e79cbe0cd4127c00f05ce093c24c42e79cbe01040078e3118320b9c56a8c4309e2397c105800f130225fc621888f083a2a5462542e7801e291472f80411c620d540338e31001e310c3ba8148854313c4513424b89d20af2028c24b1d9209347d8404185ce09246bd804f0f064a1c1f595f702d207540ec83e5290a011412883a1063e13ec0288041008a4aac15086c9126e1cf4346899108aa48fc1cb847485cf09246bd804f05ce03cc22242e7849235ec027878301e6094402282e707ca236434a89d08857166c1cd4413840207ec565440d87820ad2205ca110ab90f1e08d943e877f13aca72439f9b6a09421cac439087a056c334436787520c1c1924247846e1d520efca831ed643c487683672185074e10a831f03bd072e5238a37006a290a048c0d71f8901be037869d077e397a037c09100de1cac396832308da06f2000c001039506de00086fa81bf000406f418b800215da0c3c00126fd05c6000935a82a700040e9413580021e5208fc0010f9102de000887c8127000443c4079872a1752037c53f078a4cbc09a80791b5201bc34e853f078a4cbc70c811f26a24f9c04886792bae1cfc37385f7012602dc3894079812219d400783bf0d3a01e442381870e8205c409a853f078a047c37c83231272062c955825f28421cf46c485df032610840db8ef521ae43640a990cc836f27b45bc897c83273f6c86984bd21d9062ea1c9420830f0244375859082e3119c09a4153922a4c1454341358a7e5034048411f878a4e4203cc3c50a7e01e2081c0b9078d024629f809129ed02c648d892c812302441e28079032619a408f87c31369024604883c50162042c10388b91192) (ReplayFast.packedGroup 6 0x721aec06f167108de0378bec8023004400c82370eb90d4e00780ad28425214ac683a10ec612640ed94450f8e36ba1a3d19b18b20b745364133a37604ca0cfc0b50056067a19bc7590e9a10aa17bc07b00ea1a1c3f8815885a31d3c1bf424f8c72081600780ac83fb1b340b941f792f625ba0a7c6670db21a140a741f389f61b320e4cb15000902b66218035039207cc05687832aaa0fac6bd94e900f20e1c52281f115aa12642ed875b186e046c0cac50f01ae51b40ca40ad83e6039461380ad006a07cc0228ad5068a30343499351284107ce62481f703e6309c0fe8c4915aa00d41028a5d1819081662481c915aa07fc46381f703e6309c4c0897f2b1a0cd4a42849918324c6c62541fda7b249d452283870f02080c62594030db607f20fbcc49006a07dc1ed80ad06a60d1c56a8c0d00fe05541fc41f78392291410188c710ce228443487f310a60adc278824f006a309c17b88410fc230343f487e50fd61a14127803500fe4f6410592751d0e0e1c3c08c371896111c09092f903ee12146958647066d07f61d08c18815b072405641f387b650820e4c5330a620f1c24c40e589ae00d2056c0ad01ca13c462440e5806a135c05684f315a902b61ed886d006a0e1c16880ad181a212c1169420815b21b495a886911520b441ae87f310a60e1c127820507b6072456a8a4505ba07f462483b30cbe02b461b81f32712312c3758c06815b204c22380e5015907f61c385ab10861bac1d241c990da4ad443487bb000a1fcc1688035008a07f452e8061189207241338221279e13ec61b42d187b60b4460c806f071a312a1e3c06f189507ce1ed878518920f1c56a899d256a21b4434838700de1eec3f988a9093226bca348c0d03e603e420a43c7988613f41d3c4f100090e964a7877f0cea30121cbc77f0cea13fa1cac7bd0d9d028e29a8a9501464caa166c21d059a4a12077d5f72b2203ba036c5e3122a01b4445437fa3fa013a1bec07f00690dd627593a9251619aa1b9c56f16950dbe1d293d886374eec3948004831b3e0c0c68f7a830b1dfc0c240eb875203aa0a4c1490809017e04e805e85db13a41e342e38022313a161c10b0bd109ee2c988f8849f092412740018a560002120c77f0585063e1e189be82f3049c285417397ce05e40b98b3b031e2fbc5be8241178e53645f58a310db6059c1c992df1b8e02742fc942d076a1c32120c9bb074653620e3ce190afa1a6c34b827a831f2fac0c782ed173d063eaa8918082f31bf45cf41498d361d2a076c77d251203fc29981f90292035c076417397d628c49bb83bb230103b643488670f761f040a281c7031d03ae0b982ff1185038e86f86a521c1022600284b7008101cea658b1d02f1010ea1080731396532c2cb804311c200240aa808880e75084022803d00e60c6c338871701c60902039c0eb006a01cc33440eba84200d4022803d020a221c58988550bde08bc0868097039a152c2cb83d901d5022602286cb0b2e0c8c01e803905c6508438d8c651626133c11880ed02ee022423486ef0cd1022600784990f6a022429b87f908de4312171c045001e1b2c2cb82e30bda5084632861b262608c4320884685c71b2c01c8045001e0c8c01e81df28421c6c632822f26262c4c26781e1019a09841188235108e03b40bb8499068a24dc366852109c60b8c61189170a5a09b2100c20103f62c121b4c81506bf2e4c197833b06872ccc59c82f514150cee29b8944865f288c5e082f5178908e62b5857304720cea077c5b301de26f2184cbb9177e50b45d841858ce60612173c23f05890b8e27d8418859b0f0c4a642b1a94e09cc529427997ca2f4ca2d886c84a30f0419241c5838a21ca11ac00f046a28da0efc00f24e22b520d9c00f18c506863bb8773184d053e3b588a70e1d017e07c85230312017a0a5c73700ea053c0a586bd0219064ea668264831b12d47ba84b10de902de42280b682a7176c45a407391b20f841be85d10bb1012e11b887a805707842bd865102a50016039802b1dfa001402580a5806e561a039c04b00563bf40028037043e029415880a523e611b40158efd014a1194869804b1b6a038487790371ed601cc293920680e7012c0528073001e358cac68bf9090611a40c690ec814b00ac77e804b1b6a40dc87785a3014a41f4869819301c224847b541938072010425e81a08097012c7b5846708d600e40c94197897a0102025c0f321e200ac77e804b0fad029601584311df9012e017828f242a20848fc80a50b62012c871845921d902a61918040814b17e40158efd087a41f2025c02f051e48543a488210bc647e48358607054a1c24861402b809600ac23690f080570294869802b001e012c0cb90ef00c2162c200882123f202a412891ff055e41ac86185e313de068623590ec81530294869802b0b16100441091f9001e012c0cb90ef0492098481b93af0846117486e90e312221f52052c197085e43ba025c00f009643c4079819721de012c8788f6b004e018454181b3000a11a422d90ed21c606340438499014a01bc3d38b1d119646f483591f30e69012e0cb90ef00c2012c541842f21a6065c87781b30d5640da025c19721de012c21190dc809701842fc827920d60a9402581df08c601845418f6b0342021c2b2404b84f241ac152804b00c22a0c2fc8f6b032e43bc002842f21a6))))) (q (q (q (ReplayFast.packedGroup 6 0x44a2013c2cf012206bc8978f1100723dfc0138249001e035c0fe9129061e445c22b81b522110c3e01c8f7f0bc234443d788950646159c89841fd80723dfc3828f1101ae003c2c584590d66445a0d7c09104920b3c788830f00723dfc06b84652212116c88b808700061ea43c4898b03fa10848874091867e44bc1678f1100720c8c7bf8347035e10b421091090122443a1a3c2cf06f50cfe07986ca859f0cfc1bc843122120c8c1679130867f0cfc897843b00fe0c8c3668668867f097c82080391efe09242189109084a519c8878317103a01342d290a90fd2565a187c46922510b3e25a912283fb12bc89141af925607f205ac0b5059e06ba183c6db0f410c1630f829a82ef05dc4c743018a020c0421785c2860310c40ad42dd895a012216ad46710de3ada164c3ab2481090e17e8242853b095c54b41a18ef606846144111822246ec63b8502851f18e40514283867a122ca41932f0c01021604287db1bd1098e0278263110e013c16a8263858a31449df826284f30c04a41421fa5ae4e0490b41238a8211644f54033868e3154620834719290056aaa827b07ca4f641f1829f0e9e075c00a8e2904f60cfc0078025815a511413e803305c22b1452e8bf0802b0f8c0ec81d703aa0f943a6955504f60a7c1928015060a0e0c18381232a6a0a0c10b879f0049048e2c982c9071215fa00ad55504f60f943a783e303ae0cfc192801519de0a7ca8093d91b6a087c18789cb0246119c21c81ce8247003c21c84dd2616048a10fd55504f60f943a783e303ae0cfc1928015053e3d7ca8093d91b6a2bcc334800f08721d04091c1230ec609f414a86dd01ae00ca00ac59303ca005410f423787fa0b1a0fdc13d0081065e3698502820b07340828180819703fc02040a981520a3c2178ef5032e3adc01780cb08d211647818ef90b16021c2f09467199e2de440e81830df24704a7f85050a81032e05480cb01e63c0a065c42f032e17e40fd40a981963c0c01a8439000a02a4191815b04c23b6400785db085e108c77a8ef72616162cac784c9090d07ee0fd84748197032c01a41979dea11ac77f8323032d07ee22b8ef508b23bfc2578439000907b6afb8034838714044ac41ad842a08120bad2990dc505b61d888aa80d701d403d806a82af042c2f5407d82ae0f8c18e807c81d7306c62687c7188901f6079807d1d3e52d40ad407d81e62144075807d00ee52140ab888f1396532c3c1874f07c617e42cb859d0c3617b423489b3084a123c1a9415781e652140ab8297063e55520abc0f304162144075885f001e1d0433485f90b3a0d4a076c1ad053903aea42846501d611a40768e7b02b503b607982970cd20c7401f40eb8b2e55540758611063e299a075c0ed019603aa076c783072903ae3c1815681cf053410a8a128197174c2ed80f3052e18341fa40b595462aac54d400783c207644d380068147081407380a3157e02d45dd80cb02e6088c5f240cb814602d40f68175167253a45e993f701ce028c55f8a2f03f6227c40b883301962f9205ac1ed01ce028c5f28ead0a62070c5e9886d0362039c5f2853101463ab40ba8b3901da53a43498bd3003a03ac0088bc502da17e405782b5043609d43aa40af816a02bc3aa41ed81ce070c5e9838d178a05d459c80ed003a05ae079816a838705d459c80ed1ebd05d607380a3157e05d41cc839317a62f1419a8bbb14d657dc0b9417581ce028c55f80ff01da28bc4ab895500922f9475680cb05ba219c5e287c11aae2f8c18b951e81db039c51780a3157e07ec1c38035076a0f041d48bd316722f143b880ff0a6e1e440b386db1dc207b40b987bf27ee1a4c5ed80c502e1039e0738bd317da01bc59c80a3157e28bc5f28ead208a003c0768bc5173a071c9fb40e7a90a2fb2051c0a3167208dc073838702ea2f8c0518b3917ca28bc36c86bf058605ca073c0a316722f940ba8be30a4a28bc10182070216070c5e9827917da1b641ae8173118e13c445f86bf0cce21a45e28e6d1152412c5ce83b301ce2eea1aec0a305862ce213cc0a306b9070e0e183e717d9070e0518b3917ca05d45f18a2f23d605cc1dd80ad0db21afc1c8836f178905d60518b3902ea070c29d95cc8387028c59c81bf878200d2051ca2f12ae25540c181f5037e2f7c1b5817309ce0dfc5e28be50a66231c0e1886717c61f040518bed07ce1ba413c934b006a00741e186190a724dac99782e304361bfa1bfc1bf17be0dfc5f68be50aaa0f221bfc3e7001e0f2c5ce436b837e2f7c5f2853309ca0dac47f933517a62eec95a886910a60af41bf8be286d72f140df8bdf17ca1394517895712aa0b745f6800f031e2e7216ec1f5131a47a405141bf878e2fb45f281bf09e20e5c0b941bf878e2fb41f38be50a66060c0078b9d072e06fc9a583cb04f106fe1e38bed17ca0f9c5e98533256a219c3e08865107e200c0078b9d030628bc0a491ed178a516c17c8d4d05ba0fa41b581bf01a61d143cb847d17b50f2e199801c878f2f9451783c712aa07d44ab898d10ce1f040518bc528d22eec1e584812aea05cc9c488af26950f2e4c6886510ba1f141e4cbe3115e0dfe007837f17390f1e5f2876f0a6628bc0fa895712aa13c40b9957508122f6c20380c51b7a003c98e862b173a2f145d583a928d209cc45e814c874b0ea41398aa883d7042c0f5437f9b82) (ReplayFast.packedGroup 6 0x235c11d864d006a09dc37b827504360c7c18c8323054e0aa40018a13037a266c28a81ba8007000c47e828f06ad016601a811f002e19343ac8757009e1cf40f081d903ce086c18f831906462c4c02c80f7243e05dc28a816f1426012447e80ff0685047e1d48319029903c629d94c281b300ac24940538a0228ac161802b0a0248b4a668d7b00b600d416592f50e7a09a413b81851426036420480f100a61da408f82a5000503be5098b9301460cbc0e094ef01dd047e5c9810901460cbc0e080ef0c722c32084cb65023e09640cf40f18602110206cc425257e46a402e815b0d22021a02dc02b0d9a1404015944b006a036410e821b02ba042410880350056512c02787ab03da03c402d873d02be0c743dc8a1311f9057e015944b00b61cf40f381e1017a00d410d8b13043a03640ae810903da03c45b280df01761da400b804f0f561b34271815f142623f418880f70902155c0f9886910e2047c4298819088e1f749698c7502ce2d6a0afc3c11021016e01a802b01b207b40788b65009e1eac5c98275057e0a9415488fd1426057c298810f034a016c34f415f806a00ac3d581ed009e512c06c821b02ba03c415288fd14260a9c0af41a58c520964372415f994e09442318cef12090426a25893700ae09dc14440f183da0cbc01a802b2896036410d815d0f5603c4442810882bb091c00f89b0821307b405180ef02ce00d401587ab0d9a138c05180ef17261db400b81c10fea03fc2b440f1806a00aca2583c101e21cf43dc881081e300d410e80d903da00ac3d58b930d9a24dc13a8277057e012c15487bd021207cc078410981b200d402582a7078200ac3d581ed064a33bc366804f09c6042456785531571042621685c681e300d41e080a30eda087400b84e3062e043c02d823b0d7215fc314865d0aa6102c24082f507da2ecc1438bcc81b307b401a802b0f562e4c070944b126e0ac419786db079a0b2c0f380d9017a0b1c13480a3002e0a9c15284cf0cb62214077830902320422015c0352bee03c415382a9054a00ac2d6838f059a012c5c9925d23520fcc0ae82c3035610e400286dd0d12095c06b855282bb00ac2d6803501e2012c8d483f30c16497447d821d04ee15fc15482cd05820a941398269006a57dc509800d02be14040ad815d01f207c41af8b6504ae047c0cfc4e50009057e01a95f7002e2cc421986c503ed00ae01a80f104ee14bc01a821d01e20a9415482a704e609d4134821b2bee15d43378983033e0b2c0f380cf099e00ac0868a1301f2052c0068369049a2bf481740f1806a0874078831f0622057c0cf82c682bf173c0af868d00b21cf40cfc4390709057e3718c5114de1a4c02c40f1806a0874079819704360ad40cd80f10dc636fc0f140f1806a087410d8197033603cc15a894d0b9e098cafb866f06ce0c9423380f502be0c0c213860b07e6089476782dd033e03c20cdc2c50dbe079c0154197863a00e407982b482bf14040ad411f823e29cc1788a84823f0bbc1798cae81df2e5450540eb8f360102058c3d10186047a043c03d0e16007c058407394d232546c68c9080bf087413d82528053140c0e440158b3234943008196801b0034783801508ca3c4a00ac015000618e40078583001a3c1c0af8eb908c6115c7878f091de623f43e78893112222343d688970f1a017c78a83230051017e2c186a70e061582014c0491d7e00a46cb400d801a3c3425b84b501dd003602f821b042a00340078ef3002a000c0cd8f0b010e0c8c8dd8f150d4e140400a8072810f057c75c81a51e12021c00a80030b0e012425e8f0f01d6563a0d2c1b5009212f40d241b586463c5425d81a588b23c3a0cdc4a9095603be0e28f1481d706d4075400d81de01240c1800f002a000c2c3815f1d7207f478a84bb1e1e066c0d28317001a107c0878083199d07f607781c586460122077c183001e0054001858702be3ae407c81bd08b20a4c784407391fa05ca02fc0730092003c0af8eb900be3c3c01780150006161c0778f132b1e20943d784591e12021c6cb8183036b178440e8821238247e422787231c2103ae2348f1280e701cc7898015049e000a039cef3002a000c1918f150d4e003c2cb83170bf2010ca42958d2aaa01cc075849881df12f4077415f8072012423584671e1e12f478340ef88d23c3a00ac439002a0e7c10d8f0d036a3bcc2c980ef02be07142d6827b085e3c1c21a81fd0af209dc62d873d14de079c13c41fd91ae12d478a41c5873e03bc10d859300260c342b689a3038a1ef417d81fd0b4e278a0fecafd0b8a215416382cb002e18c4134813f099e0da20e2c39f293a171418940ef8b260f8caaa81d703b24a14a4e953504a60b2c57e80ee802b10e478681b504c2085410b800f038a4f6414f9555002a4c2c18c91ed004907160228edb1de6358c14c885503be04ac0fb8235062e0ca477741b5836a3c5421784391e0e12d478641b59de60c8c21c81f702b6003c05682150146005c57e955504f506be87f824f21f902462fd81c4804f03cc03e81b28007431c01380490122442400184b72245000e0489109004e012400184bd2251000e0489109036a3dfc0d789d90f5e06d47bf8459222e021c001843b1e2106d623591290122442401384bd009106be013912f08d201248948091097a4422048c42d004e448c02484630966)) (q (ReplayFast.packedGroup 6 0x50841be815480c700d4a10804504c20b2a02fc00f28424f6401240498c26555451d404383f207d4521403f988e305c49a8c34804f0d8c58c82ea80432eb428c918f0d52460a004c02701e6003c0568009007e0bd4010806f093212940218049290a077a024c4e3001e02b403784990a661de437c82f5006a03fca42942112e625c4024850f00ca035c0318ab302ca059c0b1878710160e740ca4049823604646108c5f1805010ea428c24804303cc00780ad007e0b84004802709c617e40218597009218740108503052e19a41c3805f288a2fdc5ff82030119017e07989cb2996269400780350bf2317c36f822100be311c6228c3d0f16053c605405f801e080c02f8071285630240468c1080e330fc0468c4c80bf2b640468ad080b750ac11a402181e600d42cb800f015a0bd427184fb0042016c20b822d03b20fac0d980bb0f6a308460f823518460c2c310868b08e1016e079800f015a0b842fc9421288a2fdc5ff955504060e1c046404981e6532c4e585970afe17b401387df009213ec2349430809303cca6589cb0b2e15fc22889a5001e02b401f82e10012009c2718503052e19a402d80490dbd016e00785f928420e840ed4049a99600d42cb87df139615fc2f68417045e07840668521091a1c52021c43b004d00fe013843b001e03cc521800913ea07fc0568779008a00d401384e30b2e00fc24c80ff0a664a2443387c100b6010c1c3805f1aae2902021c00f2a02010c0248a3b07ba010202fc6e90b2e0e1c3938731032205440b088f70a3a17b42f8857e80b7009c27180f3001e02b45218779001227d40ff803f09324a2443388a10bf2186c58e8a490bda15c451c805b148201c46a792fb070e12541ea84fb148d016e01384e301e6003c0568a430ef24a2443388a110ca217400489f501fe17e4706832d29d628fc1c3865f09f619a201fc00f0bf201bc30d8b1d14921144520808d070e3d7c02180990e350026079800f015a00d401384e30bf2140427e807f0b2e00fc5238a43147e1dcc341805b2996272c30d8a490cce00242288b1f1481002600785f90932002412a838727b1016e00780ad148e1dcc0378499251221a43f983e7001e00d42cb80452842017c2f78299176a088411a8919279d00fe079803500fe009c27e800f015a138c17a803f284206cc61094e510d2214c02d805f00fa174c118826680fb003c05682f50b2e1b1c0048469277e08d415e8447184612049b5828a80bf50840aa871a801350842cb800880b7165c28080f32996272c30d8b1d0f0a1814989825c807f03cc00780ad05c200d403f8597004e138c2fc93d924ea1e04a6589cb2b1a0e840ed800982aa0022013c0f3004e016c232803e80b700d44ac866900fa010c74f403f81e600d401f831d1d3d00fe0798035004e25640078741000a11a402d803d007d016e01a800f007e04cc07681a3059256346349421045a211a013c0f300b600d402c800f08d211b403e802703a613cc0ef405b864201f4021405986463a7a029c6911501007602c801d05b2014a00ec05913aa004401a805b015e05cc471801d07b60eec9ec83e3010e56fc05195351416273c0eb81e900be16ca057c2d700b20b6c02d85bb13aa004401a83bb27b202bc54789bd151a28141aa82a080b700444de80cf0df2016c02c89d5006a03644718a2501460f941dd93d907c656fc3a7874d1416273c0eb84cd03d221942d988031abe0cf428f8a9105f21ec206cc0cf0ed601644ea803505b60b5c1dd93d9151e2864546804f2762281426688fd10d20e4c0a38a6d066a298a067c05b13aa00d404382d7015f54044e2408794665544512405b87b6007202cc05900b6285c52a405b802226f402c805b010e0bcc57185dd00b200740579485138902be4ea805b009e021c02c82f315c6019c006801d006a0cd41dd8c5907260fda043c01d006a0eec02c801d006a021caa889c4810f283c02d89f703fe00444de84f700b20d5452b85c10eea0074266853510d221941fd814710061d0c3418a4b14a20cd48f68a4d05f2059c1c9836c80b70074ac8803480b32ea450f803513aa00440b9801d2b22273c99888651006015c4e49485066a0f941dd83e31712147c3a78b2d03ae1b6c0b3839326b20db202bd33110d222a43f984f70eea0d3408c940f0d62175c9eb405385c2028a008c03500220472015cbcd05ea28a2008c0d900b600ac01a805700a600440709567257d014e3378677062a546c17e82390f9a3362008c0a300ae1a4c02d866f0cee1b8c01a8011010e0164135802b0a9a57dc02980170f56013c98a81f714262b3c2f280af037a13cc14a846901ae506202bc05900b619bc33b86e304d600d4afb802b0f56036432f91a900ae004c07086df136e0ac43b48269019e03bc1e0810f1021036602c805b01b21aec360826b0caa18b446b40d981b2014c027802b08820ffc08f4057a99a1b3c02b82770f79047e01a80f3006a57dc0298017023e13cc5b2872517c9047e02980352bee02ec02d802b0f562e4c00b94cd009e197c002829d01461db4a0c813b159a131c01e815d0815036602d802b006a15b406c819311ad036602d8059006a15b435d86c10caa235a02cc05b005600d43ac80590ada036413288d681b300ac210922c80b300ac916842101b2016c029804f006a57dc08f805904ee) (q (ReplayFast.packedGroup 6 0x251c4a48bb30d060efc0908acd25b6059c43281350862031405f80c10d32103c01893e08027004c13a823e80371a3c19c40038172085415780a9012e006c045859b054e00ec1598039003a0c640cd8bd5103655dc39e80b7000502a600d80b30116166c153803b055e0acc01c8319042a0074008819b17aa0b4c33d95770c96000c496925c8037022c15382af00360c6410a801d1136039a00dc0b30116166c153803b055e0acc01c8097042a007418c881b2a022c4c39e809d003607840ec81e701ee02dc38880a923da0a0c29c94ce816f10ec00340a98626032c00b408b842a004400e808b01720a9c01d82af007208741928bd5113603d400b8083013a03fc07584671211022e05c82a700760abc15980390116085400e821d2b220c940cd8bd501524df431786e306ce0c0c50991a924ba000a054c73d044e055204ec3430f320bcc1788a148117070c008402da7b200b2044c7df0a3a117c4694081852250b446f406d81a6551a034c12f0101007e044801e80c7003c01f8846805f1144201402daaaa0f943a78110803f002c016843d21ae002486c801f005e0a9c127402f801e002486c90690bc610f486b845d00da245486790311116022c12f91bd003a0adc137401f801600b400490d9087a435c034801f009e01dcac5824e803f00bc21d800921b21094866843d21ae00dc03f807500c6007c04e82f7041618e408480a2813b027486784590d8502768688005088611d424f812321b648b419b401f9ece435c86c85830b420fc4002801f013a433c23a85e10a8214144788837015243444f5922d066e5672054c4952496426c31f821310ed027622c845300464352031c07500fe10ec00490d9087a435c21290cd0b42132426990310f1e209c43f806280d3002c016843d21ae10ec00490d9000a01a403f83e70c72020c05184f116c901a621e843b2a8e002486c800521ae18e49e5402f80de10ec04e845903d63204818843d21ae002486c8583084a4334017806909921e3c413887f01c233ca04ec43b0012436421e90d7084a00dc86784750bc214ec29f802f013a01fc03a810b09de015410382c302e61f2c0038b9707ae038415292ae813b10f486b843b001243642c18425219a16841f88037190240c4107806909921e3c413882910fe21d4679863f049204b44a089a10e9e1d7c24b84da80d310ec00490d9000a10f486b863913c100be00286a10d4a436c2cd831f09b213bc0e4402d8862002e0058ef51436002c77a802f00163bd404e80691e0a02a47808463005901a6034804100163bd423184bf1dfd01a60058ef508c63bfc2168005064612c4782402f88ce3ada005c00b00123c0a005c069005e002a034c039001500be18e800d0b160b5441091f9001600bc072819d06463c12017c58b05aa20848fc8eb7005e3c1403485e11df212ec06c400b87fe010405b800a805f02a401740b7808211ac25e8efe815702dc23f402f9e020384133828e801703e475b8ef5005e162c26084ab097a02247828efb1dfe02a43278f0108022074412882723821ebc07484c909aa3bdc2d0841100160c7c055800c81d31244289850511e23be2072c6391e020984008827a81b3116477f402d9dfe0c8c020802d097a3bd2016ceb7064601040c4802d0b06003c31c846108ae3be2058c04f001900063b5868305da000440794eb109e18cc45240858a6a485c43388a10f82219440188710ede0f34aed8e0902ce4cac36d942d013e1c3c3228115016204d4060808481a7003c04b83c5078612641d683b90a02138c00483870cea00440a980d30a4602b405d80d90aa21de443388710f82206407283df046a0d1404340e59596304c07f92a681b330945698ac72539034e33a877f0e661f0c12040cf8eea0dd2057c011160d02661c98306812f00244a6408d8dd605b2043c03f03bd006600c82e2810700448c040638b761d4a02fc0110b9900063b5800080b30fe401a403f806a017c022803f0b8a08bc11880e500c60924007813700fe002474f82b900b2042c18e8039021a4f6449d8083010e2da401380ad036613c43a89418810f00d4124800f031a1d44006403f80be00d4022803f05d21cf201fc42d00be00d403f815500c650bc1178071042e086427e84e301ca0114007803f2b1a01bc1038af50e3a1e1411e8dbf08520e6c2e3403f806a01fc031926f042e017ca17822f0462086400780ad01ca142424c8991008600fc24080870b0208d40d994270a6621c440c808d127648fc5c5826d05ea183c1c58a38811b003c1c3831f0c1e171c51d4087806a018c03f821700be50bc117823104324f641059275063e0c443888925034d00fe0078499015a039402f80350a12021c9ec927507ce383c1c383a10ed21bc4089808d284631146168621007d0236434886710a62284046844709a21a0c607408d987230ec1838c14810f003c11a81a103664a244348853088e30c203ec5f311ad017ea10800f006a02b4a2283e70ec649d43b493d9010e017c271807f03321264021898d0a6a219c3e0954d063a0194707932b022601f202fc05f010f082ca10405f80c600d41be84cb2446056c1eb83230d9a0c7402f406380c64f6421c828480fb059c1e68535001e0aec8e780d3146901960078e7080c701940314071807a042c0e6809701d205f40bd818080cb) (ReplayFast.packedGroup 6 0x360178b7100de32f46578683005e2dc465b8a79040632fc0068d3b0216081c2e594d1024e041a017ccbd2126003c05689c3138232dc000806b005e32bc04085cb014a32fca0b8555192a05fc65940a5800232dc00780ad197a424c035802f0102172c65786830a6629e410181c7014a09648c9865f012b14e436b4081995e1a0c035853314f213c4a37886911521fcc10180cf012a197c65f86d700a6554c9e78c7f029214e4052406b94f24fec9b08b04805f32dc65e853314f213c4a37886510ba20fc401800f09fa00bc2e5938f28d204c48f68dd923b2325415b82f91956101c240931f018a11ec23f87450f2e0dc2017c4fd197a0e9c65b400d94f232fc65e82010cce000453c81b1160a32fc65780670c2d00065e88001001a14c45eb400d800238dc299869d166500060408b3300de028c51280010886087c5e5400197ae020459980a3144a485c432885d10d2214c00683871c6e02a40178bcf016602e4408800100d6055c04b8bcc81670204599810b000302a455b84f70166028c512921710d221343338001044613145e68bb309021612017c081166600341c380091c6e02dc05c853b28e626248d0847506e61bb401740b781022ccc006838701e238da059c081166603e40598ab7001a0e1c71b80b910220a34035926e8167020459980a3144a080c0548773179603143108dbd080e02a427b80f9001a0e1c71b80a30206530c5eb853b179e199c0008223179a23bc5d940818146289490b8869109a00341c38009040602a43b98183010222140598bcf0dd214e45e5932f0e7613c40628621043e36f432f86710886101ca188d171d4e120455b80ff098902ce0518a25242e219442e808117824c7c24086e1079a080c0548773179613c445b80c50c4236f44308b5d179a101c2944081801a0e1c0048e37016600da023c0d1026a04e406e8046801b38dc0408009144a02a401b80b3178200340378b1b17ad003671b8081001200dc0598bc10146289459981670a664b7c00980d7001902ce71b8273003902061d480a3144a080c054894917820f0c1e08bd716661f1c6f9886510ce1f0445082e100ef14d42fe8077285a02042df407f82ce1db429a807e815300440b9405b8b02021c02d81b2814b32cc6578d5b19290266a058174812f1a0c27388988117022c00780a913e9022e00789f51406026450094851412281404b8a8d014a27ec1d1833513ee27e41e886232bee281c278808a814b5214504809914021b6404b89f1151a0ed41c994032aaa281a04cc0a5013202be10a801c815737cc43388a10f82219440185350db60e4c7048ee124560be407c865f076a0c9204cc09914121ba429c921b13fa2814178821513e5026650180a9012e27c46f9886711420e8c4fd809713e20264afb8a068153085400b409780de2824ac6800f13ea025c4fd89fd140a280c10a88bf015d025e04b80a5801e27d204bc3af02d62b7204ac68309ce0d02045c68508e101fe03f80fb0ad10216009826681031a0433f829a80ff485c43387c10406021407e8ee080ef200c3bc932b0db63824aed8187072650b44a8922b0c8a0c12034c3af04e600da030c6850696170432b40538026002a026c3bd012d012602090d9098243fa022c155020900de00182b4803f0044905801c8027007c003c0070b3600240228215063e004c01b8179251e049c97b804b046611641414037806e32040344013803e085421d8013009d011618c8006807732341a48b24804f279411b401f800e166c21880370876002403084ed1b6a0c8c18c831f014a092403f8077001e02b4013803b009a555404b866f245a0bf4a108c65010e1ed41c08235003e26dc3b68345008a2b0460f80bd012a304c20986210db601246c6840700a630842748977207e0d848154049907e21941f68ac6808b555404382fd046a0d1400780450091013604085808093003c0569555012e19bc91682fd2842300c6158381061626dc198876d1826307c05e86db0c4202aa022c045015a092420385a51a561f4c3f487fd10fe007c02483db05ea1604a108ac105020b92024c35906b60ca4024824f247a42ba024cfcd027e42da01dc00f015a0b7c1708048804f1a84003843b09da01fc18f8081010e01ec002802189ee06ca003c43b0012001c6da86cd01160c6c01d824900fe097c127842500425084043807b056e001407182a3207100866da86cd0636003c056824f04be0924218874113321a648af9055009a00840139467103a1fa4114822b056e0c9c0124021801e11ac01094852b1a1bc2045c007006a10ec0038db50d9a097c00780ad148e022c6229485189a563424c8df305c221945fe8803046e0a7c13483a1261a306a045c43b000e36d43668580807700d4003c08b086200dc21d8215043a001c02781cf003a004c9df803b0fd9022e0a581968103003c12f83e3053e0f940eb82d1004901ee0078075908e1424a10402d9ebe00b201dc7cd18a100c617a80a28057000cab24013807e5644041801d14560024008807500260b9c02a810d04d209cc04e802b0b8a00c404785cb125e0bcc04083c31036259a018c061003d00ae03a807b003a28ac01f8013022e07c447280db021a564402a809d05ce09cc2128061048a134ca78859f003e037c04180090022023c2e5892f05e60bd401581a9065e)))) (q (q (ReplayFast.packedGroup 6 0x7615b801c815f0a64012401980320092055c7390049012e02580248153316c01240a791360092052c29f0049028e49d802481431424012409f856e508204dc81b0049025e4208024812b22c4012408d8dbe0092040c2cb004901de066802480e308bc012406f84620092035c277004901a639e802480cb0c940808ece806700cc020405d8002027401882f1071629b2028c00117260274402832e809f50841168062809b007c09d8004808b030c06380a68077009c0f2402d8c023494369402981c2003600e800d009a00b40048028805b013400695f7007605cc026802d001a0ed41dd8044809b00b4006800f09320edc016800d001e3d7c24c404787460092016c02d009a011c1c38a33001e2e840518be90012003401d82e1004a57dc01b8173043609d402b8bbf07ca00643a786fe808f00b4026800f1742060c00681c1076a00b4026804f1792059c1e680a314662fa43bc895d12be00eca2e921725be15a4432809f0142011c058404f805a01340078ba100a20032026c03b28ba0034051804d145a013c0558a2300a30e8c00e404f801e2872026c03500765174004800d005a028c008801d02e60e8c02680ab044600a45d8404d803a00440b980a317b2188406283a30d6e0e8c5e1816701461db4a2e800903162ee4014c3b5006e012c14f400d8052000401680a3002200c44ef800d12862ac2014c02d002200a45c9402d80de00b2022cb3700ae2cba016c0a3005a282c17a8044805b00b4a42803b000200d4822801d06660cba022d485000100b601d8b37001e2e6c0c780ff005a5214156402d831e0aac016403b957a028c00b80451536003c557803b07462ad401c80ab290a2b0a022c0170776003c557403b808a02bc01d8204808b02bc01f403b81160b840124033800a04f40294025809e01ac01983a100760114012955500e1011601d804f00a201140268c6080a35554028803b815e00ea027c04f00d10136004801d065601da019c03300ca003c0408d7b00ca003c026805d17f200cc032800f2b2202060268ac515ce02040288ae081032b8c1f589cd15c207c40558a9e809b0f9c5708ac5009a0142032c065010231bc0408781001e0232040c051003a176c0368065001e57dc5ff4065801e019404083bb17f1020610483eb004901960328b57093257dc012406580ca00940578bf880cb00cc0328783010202369a38bf881031e0c9a3839312ca258c03f8a3480cb31ac0128783001e4d1c0564033806601dc62b403398b200ccafb806480ef0144038c069009e01ae0578044809f0bd40274069835a0072030c53309e2080c1e6816724524a8404f80a1008d0176028802515c901460579485004a003c5ff4025804a013e057800f146901160078bf4804b0074486958d004a02bc0dc4025803a0094486403d8c6a18e40db4025801e080c37c801d007a02bc13e80ad158a00944b284cd09ee0cd4432886717e6076c3e088a100ed00f6ac8803e8077003c5fc4039840607fc045402d800a002c020402b853e0072013c5db0021007e0a081fa803700ec1aa8a588017006c009803f042a00740aa81cd063a0c5c0a693d9000200c4008821d02160c8c01c8009005609a4038827504ee0064022808f0016007c942805d047600bc2bf805f0e762bfc28b8924803f002400e815527b2020c00087770532007c4b380e100be03ba00dc01309c600b400d809b0069006e0048317063a004c01e80f9042a00ac008801d04ea009c00d80010106005c45180510062002c1268a2d00ae2882016c009063a00f427180f90442013c10a802b003a012c8d4802d00a302ec0008083002e0ddc0188a2105e2298a018c2ef0061013e1108317063a0c8c01e800f09c603e4056803504c2013c0d980bb2842021c3bc8509045e0c2c11a811906ee160449b806d09f60e043da94430a6221a443287bb0fe6050c0a283451582308460980d50d161f7436d818704fe0d849a9404f863a00f4ac683e52aaa0f8c8dd874f06c900be87090fd00a23dca014c029005e06fc02a8083009e002c00480350002007400b806900c20e3419782f105de09344ca406180022c0441d89df151d00be05c8034805300d402a80290b0a00bc8f6405580aa00040d882f512850156085820700d610ec02a85b906f900be5b783c1062e03c2006c08309ee005a000c011001a2d94000400d801a0024000800f0ef200bc09b81ff138e509c43488651152200c04185c106aa0bcc312871f05b62c3c35a8a3b14be199c5278a730e8629f41e1806f006e0ccc50a826914d20dc417c91ec805f020c00b808100c200ba039d3bf078600dc13b81ef25de08743e640618a6214cc53e806f142900be0068a710c4213c40078a3b11e623d400085c10ef2153c434886510d6214c42688a9107e217444e80610c7a297c017850500e629cc34186af0cbe025402f4073907e188427e8dd923b2101c240847f08f2074406485e129fe470441b888b00e606dc2fe867f0d0221da039c5e10c1238442c484c2805f00740068a710c42003c51d8a75012e29cc27e8dd923b2101c212848116de00bc98f87c500e6023453e4097841a025c53481c714f9020600682f3000101ae007897915ee16d2017c00f1476049450a400d997a29e4000802f16e2003403593fb160a019c029406b8216081c27e812902b1) (q (ReplayFast.packedGroup 5 0x9c001c0070006003400280010b020084043400d8002001c001800500a61b34191801f010d000e000807b0002001c3668009001e02b400180a115822b1c00684f300260c8ca0c804d159900360008c66800f0004003800d010a088400180a100b5003600582170432021400484fb085a003418c866f000601bc012807d04d601a405487df03c2079c489400d8002010400780ad035e0124260863921ad001e000800f00ea000410c84e3010a003c05684fb00da001c18f831900060284037802515822ba456388d704d614c404a87df05ea09b2003c001017613ec10b84e3010a003c0568937000602840388ac1158e509c4348853085a000400780ad001610ec2718087046a0bd4610824b088e308c24089eb08ba171a001c09f0003000c0138001076a09ec10a802a8003001c00a8003004e085410e827b000210e4191831904860c4c00b4001802a08540068003004e09ec000800b13ba22ea000c015042a00340008003004e09ec008832500360c4c02a80b515fa0d3c1a882ff24f1006e21c80178066005a00ac003004e085413d949d003a02ba008c003004e085410e827b054a00ec00e808c8007004c00895f7042a005400680e1002a00740068011076a000c053800b07c60f9402581d70e9e46a426f801b05e6241c14e8004802b5644008400380220eec009821500220ed41f181d72b2200a407980372bee554410e80150046140c01791a9000600b4192402f8022564407983b5006e00a400e804a80070044ac895f701e60ed401b80290046140c00183e50e9e0f8c0eb91a909c233bc00e80aa80471b4422092c92af6012a00ac0112b22003410e83b507ca1d3c1f181d703aa00a4afb9551005e0c641698d25067a02248d48541004600540168b15124500be0089591001a0ed41f2874f07c6075c01480f3006e57dc192801d008e012c8d48cef09c2140c00d82f30116241c14e80328037006c31d8004802300bc10a8010805f01440178031042a0034000834f002d00c601780f3042a0004041803106a2023c517807301622ca451188bf1459014610a801c805f01440058005005e08544ee4029810a00a2028c02f01e6000c0298215001a0004041801d002e0384178825b049a019c3bb801f118a298c025840d006e0f0c006800117260274a1d8b64805f08540098af700ba000c079801d01560274009800b119e00bc18f803704e209a4035805107ea026c38c8080805f10b4210805301e6019401783c300bd0176009815b0646000400180f3063a020c04e801d12560e2c055805d065d0146000809d172601440ee8b64804b026401240b1874a0092039c0730049) (ReplayFast.packedGroup 4 0x2e001800f2b1a0164008800d0016004c0148221002a37cca158865008e008400f806111a100560078a6b00290046001800f2b1a01640219485002655540b483a1063e004400b803300820f3c08c816700ba015c007803709c653944328135018a0062008c0032aaa0c7c009805d0006003c0b483eb03b2555418f83a1070e1e0cac680590086521427180270eb6016ca25802500d209a401780ff009e0cec0ca8010805f003c003942d00390096170805680472974170809700650036007805700460094016800d00fe00ba02bc00f00c500fe008801d00ae011a001c00300690006000803e8087000402140658002072a031c001015900d6000803480bf000403c405d8002299a02dc0010de10166000849880ab00043c540538002392a028c0010e81013e00093a6809b0004474404b8002239a024c0011491011e0008c008083000460e403b8002290a01bc001188d00ce0008c1080630004626402f80022b5a016c001183500ae0008a46804b00044c3402380022612010c00112d5007e0008968803b0004564401b800228e200cc0011865005e0008ad8802b000460540118002305a006c0011889001e0008ad28007000401f80010006001c2c08087001a13d4002400d8002027c031804f00b204ac00c80770e29000e21c8002800f))) (q (ReplayFast.packedGroup 3 0xec0b3808b131a219c3e0850c800b000401a800f00ae000c0089485001a000c0078007002200241f181d5004a025c05380a504d201bc05180510006003cac680590022002c0028055285a00fa004c003001e001c008838707420c7c012809700a2000c00780572b1a0164008800b0012001402a8df310d2219433386bf11523a4c8c587430079001e02b8003001e0044a428007001b00dc00b80230061001e001800f0022563402c800707c607540128097014e0294134806f014600bc005803f285a0052005c00f001a0e4c01640078006003c12480112b1a01641c383a1063e003401280970872002c0038b1b0039) (q (ReplayFast.packedGroup 2 0x140038065012e188c1e8808b007600ac27b80390ef2012c026958d290a0cd402c80490036014c26685350db6059c288876110ca219c04992dd0bfa1f0433e86810d463b840b8809101fa1e9c0224007806a000c0079555070e53a402c8783000a3894a42801b0092001c001800f0f06017a003c00f000a) (ReplayFast.packedGroup 0 0x200d40018057001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36260 : (runProg 6 (evenMask 217) (s36260,get4 s36260 0) p36260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h42 h82 h88 h90 h92 h100 h102 h104
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s36260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3587,Z7143,(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R Z4746 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5340,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2774 u38 38),Z6513,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z188 u72 72),Z3794,Z7451,(R Z188 u72 72)⟩,⟨Z1065,(R (R (R Z4880 u72 72) u103 103) u120 120),Z1065,Z1065⟩,⟨Z2083,Z5606,Z2083,Z2083⟩,⟨(R u63 Z3023 63),Z6669,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4040 u72 72) u120 120),Z7688,(R Z480 u26 26)⟩,⟨(R u90 Z1264 90),Z5007,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u100 Z2288 100),Z5995,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3190,(R Z6826 u92 92),Z3190,Z3190⟩⟩,⟨⟨Z669,(R Z4303 u120 120),Z7841,Z669⟩,⟨Z1496,(R (R Z5187 u112 112) u120 120),Z1496,Z1496⟩,⟨Z2541,Z6151,Z2541,Z2541⟩,⟨(R u127 Z3294 127),Z6990,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7172,(R u65 Z30 65)⟩,⟨Z917,(R Z4771 u72 72),Z917,Z917⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5367,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u63 Z2814 63),Z6551,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z258,Z3847,Z7578,Z258⟩,⟨(R u24 Z1092 24),Z4909,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u42 Z2140 42),(R (R Z5702 u112 112) u120 120),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3071,Z6701,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z531 15),Z4120,Z7723,(R u15 Z531 15)⟩,⟨(R u90 Z1333 90),(R Z5052 u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2347,Z6031,Z2347,Z2347⟩,⟨Z3214,Z6859,Z3214,Z3214⟩⟩,⟨⟨Z708,Z4424,Z708,Z708⟩,⟨(R u90 Z1527 90),Z5207,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2597 49),Z6258,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3355,Z7029,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3683,Z7350,(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z965 u81 81),(R Z4794 u72 72),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u100 Z1868 100),Z5411,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u49 Z2917 49),Z6580,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3880,(R Z7637 u92 92),(R u15 Z305 15)⟩,⟨Z1168,Z4935,Z1168,Z1168⟩,⟨(R u42 Z2156 42),Z5752,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3109,Z6728,Z3109,Z3109⟩⟩,⟨⟨Z585,Z4196,Z7755,Z585⟩,⟨Z1393,Z5075,Z1393,Z1393⟩,⟨(R (R Z2397 u106 106) u112 112),Z6083,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3233 63),Z6895,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4541 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u90 Z1543 90),Z5247,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2665,Z6336,Z2665,Z2665⟩,⟨Z3452,Z7077,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7417,Z141⟩,⟨(R u82 Z1000 82),(R (R Z4834 u72 72) u112 112),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z1959 102),Z5463,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2966,Z6611,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),(R Z3980 u72 72),(R Z7659 u92 92),(R u1 Z414 1)⟩,⟨(R u24 Z1192 24),(R Z4962 u112 112),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2241,(R (R Z5869 u112 112) u120 120),Z2241,Z2241⟩,⟨(R u63 Z3140 63),Z6777,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,Z4252,Z7789,Z618⟩,⟨Z1453,Z5127,Z1453,Z1453⟩,⟨(R u49 Z2515 49),Z6118,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z6945,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4700 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1648,Z5301,Z1648,Z1648⟩,⟨(R u49 Z2706 49),(R Z6458 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3545,(R Z7116 u92 92),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3596,Z7159,(R u1 Z7 1)⟩,⟨(R u79 Z787 79),(R Z4750 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1782,Z5347,Z1782,Z1782⟩,⟨(R Z2778 u38 38),Z6520,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3800,Z7474,(R u1 Z212 1)⟩,⟨(R Z1072 u81 81),(R (R Z4894 u72 72) u112 112),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2109,(R (R Z5647 u112 112) u120 120),Z2109,Z2109⟩,⟨(R u63 Z3036 63),Z6679,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z496,Z4056,Z7694,Z496⟩,⟨(R u90 Z1271 90),Z5011,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2312,Z6011,Z2312,Z2312⟩,⟨Z3197,Z6831,Z3197,Z3197⟩⟩,⟨⟨Z689,Z4308,Z7847,Z689⟩,⟨Z1502,(R Z5191 u120 120),Z1502,Z1502⟩,⟨(R u49 Z2546 49),Z6158,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,Z6996,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7320 u92 92),(R u1 Z37 1)⟩,⟨Z940,(R Z4778 u72 72),Z940,Z940⟩,⟨(R u100 Z1853 100),Z5371,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2824 63),Z6556,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z271 u38 38),Z3860,Z7585,(R Z271 u38 38)⟩,⟨(R u82 Z1109 82),(R Z4918 u120 120),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u42 Z2144 42),(R (R Z5728 u103 103) u112 112),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3087,Z6706,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z545 79),Z4140,Z7727,(R u79 Z545 79)⟩,⟨Z1343,Z5056,Z1343,Z1343⟩,⟨Z2352,Z6042,Z2352,Z2352⟩,⟨Z3219,Z6874,Z3219,Z3219⟩⟩,⟨⟨Z712,Z4452,Z712,Z712⟩,⟨(R u90 Z1531 90),(R Z5218 u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2622 113),Z6280,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3373,Z7033,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3699,Z7359,(R u1 Z91 1)⟩,⟨Z970,(R Z4798 u72 72),Z970,Z970⟩,⟨(R Z1892 u38 38),(R Z5415 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2932 49),Z6588,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3884,(R Z7641 u92 92),(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),Z4940,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2189,(R (R Z5834 u103 103) u112 112),Z2189,Z2189⟩,⟨(R Z3119 u92 92),(R Z6736 u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z591,Z4211,Z7759,Z591⟩,⟨Z1402,Z5082,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6090,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3241 63),Z6899,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4628 u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1550,Z5257,Z1550,Z1550⟩,⟨(R Z2671 u36 36),Z6411,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3463,(R Z7095 u92 92),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3760,(R Z7424 u92 92),(R Z163 u36 36)⟩,⟨Z1023,(R Z4838 u72 72),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1964 102) 104),Z5502,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u42 Z2979 42),Z6620,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3987 u72 72),(R Z7674 u92 92),(R u65 Z437 65)⟩,⟨(R u24 Z1196 24),Z4979,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u42 Z2246 42),Z5955,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3153 127),Z6789,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4261,Z7804,(R u15 Z622 15)⟩,⟨Z1466,Z5136,Z1466,Z1466⟩,⟨(R u49 Z2524 49),Z6127,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z6973 u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z752 79),(R Z4720 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1656 u88 88),(R Z5309 u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2727 113),(R Z6480 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3557,Z7120,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z7163,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4755 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1789 u36 36),Z5351,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u102 Z2789 102),Z6532,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3814,Z7481,(R u65 Z226 65)⟩,⟨(R u24 Z1078 24),(R (R Z4899 u72 72) u112 112),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2130 u106 106),(R Z5655 u103 103),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),Z6684,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4076,Z7703,(R Z507 u106 106)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R Z5043 u112 112),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2318,Z6018,Z2318,Z2318⟩,⟨Z3201,Z6836,Z3201,Z3201⟩⟩,⟨⟨Z694,Z4328,Z7852,Z694⟩,⟨Z1509,Z5196,Z1509,Z1509⟩,⟨(R u113 Z2569 113),Z6164,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3323,Z7000,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R Z7333 u92 92),(R u1 Z44 1)⟩,⟨Z950,(R Z4782 u72 72),Z950,Z950⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5395 u103 103),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R Z2855 u103 103) u120 120),Z6562,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨(R u102 Z282 102),Z3868,Z7596,(R u102 Z282 102)⟩,⟨(R u82 Z1120 82),Z4922,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u42 Z2148 42),(R Z5743 u112 112),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3094,Z6712,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z556 79),Z4172,Z7731,(R u79 Z556 79)⟩,⟨Z1350,Z5061,Z1350,Z1350⟩,⟨(R u42 Z2360 42),Z6063,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3223,Z6880,Z3223,Z3223⟩⟩,⟨⟨Z716,Z4468,Z716,Z716⟩,⟨Z1535,Z5235,Z1535,Z1535⟩,⟨(R u113 Z2633 113),Z6288,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,(R Z7056 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z7385,(R u65 Z116 65)⟩,⟨Z978,(R Z4807 u72 72),Z978,Z978⟩,⟨(R u102 Z1905 102),Z5437,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2947 113),Z6594,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z354,Z3906,(R Z7646 u92 92),Z354⟩,⟨(R u24 Z1184 24),Z4947,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2212,Z5856,Z2212,Z2212⟩,⟨(R Z3123 u92 92),Z6744,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z604,Z4236,Z7763,Z604⟩,⟨Z1412,Z5086,Z1412,Z1412⟩,⟨(R Z2476 u40 40),Z6095,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3250 127),Z6927,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4648 u103 103),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5264 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2682,Z6435,Z2682,Z2682⟩,⟨Z3500,(R Z7107 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3764,(R Z7432 u92 92),(R Z167 u36 36)⟩,⟨Z1048,(R (R Z4851 u72 72) u103 103),Z1048,Z1048⟩,⟨(R u102 Z1968 102),(R Z5506 u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u90 Z2998 90),Z6628,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4004 u72 72),(R Z7680 u92 92),(R u65 Z449 65)⟩,⟨(R u24 Z1200 24),Z4989,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u42 Z2254 42),Z5970,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3164 127),Z6814,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4269,Z7817,(R u79 Z646 79)⟩,⟨Z1473,(R Z5145 u120 120),Z1473,Z1473⟩,⟨(R u113 Z2528 113),Z6132,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),(R Z6980 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z758,(R Z4733 u72 72),Z758,Z758⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5314,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6487 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3572,Z7126,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7167,(R u65 Z24 65)⟩,⟨(R u90 (R u82 Z905 82) 90),(R (R Z4765 u72 72) u120 120),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R Z1817 u103 103),(R Z5360 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u102 Z2799 102),Z6538,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3826,Z7488,(R u65 Z239 65)⟩,⟨Z1085,(R Z4903 u72 72),Z1085,Z1085⟩,⟨Z2135,Z5662,Z2135,Z2135⟩,⟨(R u127 Z3061 127),Z6692,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4104,Z7718,(R u15 Z518 15)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R Z5048 u120 120),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2342,Z6023,Z2342,Z2342⟩,⟨Z3209,Z6844,Z3209,Z3209⟩⟩,⟨⟨Z702,(R Z4356 u112 112),Z702,Z702⟩,⟨Z1516,Z5203,Z1516,Z1516⟩,⟨(R u113 Z2575 113),(R Z6246 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,Z7024,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R Z7340 u92 92),(R u65 Z66 65)⟩,⟨Z961,(R Z4787 u72 72),Z961,Z961⟩,⟨(R u104 (R u100 Z1861 100) 104),Z5406,(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u24 Z2872 24),Z6567,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u102 Z293 102),Z3875,Z7625,(R u102 Z293 102)⟩,⟨(R u24 Z1130 24),(R Z4929 u103 103),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u42 Z2152 42),(R Z5748 u112 112),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3099,Z6720,Z3099,Z3099⟩⟩,⟨⟨Z567,Z4188,Z7739,Z567⟩,⟨(R Z1388 u92 92),(R Z5070 u120 120),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2382 102),Z6068,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3227,(R Z6889 u92 92),Z3227,Z3227⟩⟩,⟨⟨Z720,(R Z4500 u112 112),Z720,Z720⟩,⟨(R u90 Z1539 90),(R Z5243 u112 112),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2645,Z6311,Z2645,Z2645⟩,⟨Z3432,Z7065,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3729,Z7391,(R u65 Z127 65)⟩,⟨(R u24 Z988 24),(R Z4811 u72 72),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5451 u120 120),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2956 113),Z6599,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3954,(R Z7650 u92 92),(R Z375 u40 40)⟩,⟨(R u24 Z1188 24),Z4951,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2236,(R Z5860 u120 120),Z2236,Z2236⟩,⟨(R u63 Z3127 63),(R Z6767 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4244 u120 120),Z7768,(R Z614 u92 92)⟩,⟨(R Z1416 u26 26),(R Z5099 u120 120),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2509 49),Z6106,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3254 127),Z6936,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4684 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5288 u103 103) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2689 100),Z6448,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3521,(R Z7112 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z181,Z3771,Z7440,Z181⟩,⟨Z1057,(R (R Z4856 u72 72) u120 120),Z1057,Z1057⟩,⟨(R Z1998 u40 40),Z5602,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u90 Z3009 90),Z6663,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z459,(R (R Z4020 u72 72) u103 103),(R Z7684 u92 92),Z459⟩,⟨Z1235,(R Z4999 u120 120),Z1235,Z1235⟩,⟨(R Z2267 u36 36),Z5990,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3177,(R Z6821 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4292,Z7836,(R u79 Z657 79)⟩,⟨Z1491,Z5178,Z1491,Z1491⟩,⟨(R u113 Z2534 113),Z6139,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),Z6986,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4738 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5323 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,Z6495,Z2753,Z2753⟩,⟨Z3581,Z7133,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3589,Z7144,(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R (R Z4747 u72 72) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5341,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2775,Z6515,Z2775,Z2775⟩⟩,⟨⟨Z194,Z3795,Z7452,Z194⟩,⟨Z1069,(R (R Z4890 u72 72) u112 112),Z1069,Z1069⟩,⟨(R u42 Z2084 42),Z5607,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3024 63),Z6672,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z486,(R Z4044 u72 72),Z7691,Z486⟩,⟨(R u90 Z1265 90),(R Z5008 u112 112),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R (R Z2291 u106 106) u112 112),Z5998,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3194,(R Z6827 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z671,(R Z4304 u120 120),Z7843,Z671⟩,⟨Z1497,(R Z5188 u112 112),Z1497,Z1497⟩,⟨(R u49 Z2542 49),Z6152,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),Z6991,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7295 u92 92),(R u65 Z32 65)⟩,⟨Z922,(R Z4772 u72 72),Z922,Z922⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5368,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u63 Z2815 63),Z6552,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z261,Z3854,Z7582,Z261⟩,⟨Z1096,Z4910,Z1096,Z1096⟩,⟨(R u42 Z2141 42),(R Z5704 u112 112),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3075,Z6702,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z539 79),Z4124,Z7724,(R u79 Z539 79)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z5053 u112 112),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2348,Z6032,Z2348,Z2348⟩,⟨Z3215,Z6870,Z3215,Z3215⟩⟩,⟨⟨Z709,Z4428,Z709,Z709⟩,⟨Z1528,Z5209,Z1528,Z1528⟩,⟨(R u49 Z2598 49),Z6272,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z7030,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z7351,Z88⟩,⟨(R Z966 u81 81),(R (R Z4795 u72 72) u112 112),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1871,(R (R Z5412 u112 112) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2920 49),Z6583,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R Z7638 u92 92),(R u15 Z308 15)⟩,⟨Z1171,Z4936,Z1171,Z1171⟩,⟨(R u42 Z2157 42),(R (R Z5824 u103 103) u112 112),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3111,Z6729,Z3111,Z3111⟩⟩,⟨⟨Z587,Z4204,Z7756,Z587⟩,⟨Z1399,Z5076,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6084,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),Z6896,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4543 u120 120),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u90 Z1544 90),(R Z5254 u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R Z2668 u36 36),Z6338,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3456,Z7078,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z146,Z3756,Z7418,Z146⟩,⟨Z1006,(R (R Z4835 u72 72) u120 120),Z1006,Z1006⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5495 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u42 Z2968 42),Z6615,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3983 u72 72),(R Z7662 u92 92),(R u1 Z415 1)⟩,⟨(R u24 Z1193 24),(R Z4963 u120 120),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2242,(R (R Z5870 u112 112) u120 120),Z2242,Z2242⟩,⟨Z3149,Z6778,Z3149,Z3149⟩⟩,⟨⟨(R u15 Z619 15),Z4253,Z7790,(R u15 Z619 15)⟩,⟨Z1454,Z5133,Z1454,Z1454⟩,⟨(R u49 Z2518 49),Z6120,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),Z6966,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4708,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5304 u120 120),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2707 49),(R Z6472 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3551,(R Z7117 u92 92),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3598,Z7160,(R u1 Z8 1)⟩,⟨(R u79 Z790 79),(R Z4751 u72 72),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1786 u36 36),(R Z5348 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2779 u38 38),Z6522,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,Z7475,(R u1 Z213 1)⟩,⟨(R Z1074 u81 81),(R (R Z4895 u72 72) u120 120),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2121,(R Z5648 u112 112),Z2121,Z2121⟩,⟨(R u63 Z3037 63),Z6680,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4060,Z7695,(R u90 Z497 90)⟩,⟨Z1277,(R (R Z5032 u103 103) u112 112),Z1277,Z1277⟩,⟨Z2313,Z6012,Z2313,Z2313⟩,⟨Z3198,Z6833,Z3198,Z3198⟩⟩,⟨⟨Z690,Z4312,Z7848,Z690⟩,⟨Z1503,Z5192,Z1503,Z1503⟩,⟨(R u49 Z2547 49),Z6159,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,Z6997,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,Z7327,(R u1 Z39 1)⟩,⟨Z941,(R Z4779 u72 72),Z941,Z941⟩,⟨(R u100 Z1854 100),Z5372,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u63 Z2826 63),Z6558,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3861,Z7586,(R Z272 u38 38)⟩,⟨Z1110,Z4919,Z1110,Z1110⟩,⟨(R u42 Z2145 42),(R (R Z5729 u103 103) u120 120),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3089,Z6707,Z3089,Z3089⟩⟩,⟨⟨(R u79 Z550 79),Z4144,Z7728,(R u79 Z550 79)⟩,⟨Z1344,Z5057,Z1344,Z1344⟩,⟨(R u42 Z2354 42),(R Z6054 u92 92),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3220,Z6875,Z3220,Z3220⟩⟩,⟨⟨Z713,(R Z4456 u112 112),Z713,Z713⟩,⟨(R u90 Z1532 90),(R Z5219 u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2623 113),Z6282,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,Z7034,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,Z7361,(R u1 Z92 1)⟩,⟨(R u24 Z975 24),(R Z4800 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z1893 u38 38),(R Z5416 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2940 113),Z6590,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,(R Z7642 u92 92),(R u15 Z320 15)⟩,⟨(R Z1180 u88 88),Z4941,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2191,(R (R Z5835 u103 103) u120 120),Z2191,Z2191⟩,⟨(R Z3120 u92 92),Z6737,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z593,Z4212,Z7760,Z593⟩,⟨Z1403,Z5083,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6091,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3247 63),Z6900,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4632 u103 103),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5260 u103 103),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2672 u36 36),Z6412,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3465,Z7101,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3761,(R Z7429 u92 92),(R Z164 u36 36)⟩,⟨Z1025,(R (R Z4845 u72 72) u112 112),Z1025,Z1025⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5503 u112 112) u120 120),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R Z2987 u26 26),Z6623,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3988 u72 72),(R Z7677 u92 92),(R u65 Z440 65)⟩,⟨(R u24 Z1197 24),Z4980,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2248,Z5958,Z2248,Z2248⟩,⟨(R u127 Z3154 127),Z6791,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4263,Z7807,(R u15 Z631 15)⟩,⟨Z1468,Z5137,Z1468,Z1468⟩,⟨(R u113 Z2525 113),Z6128,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z6977 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4724 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5310 u120 120),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2731 113),(R Z6482 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3559,Z7123,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7164,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4756 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1791,Z5352,Z1791,Z1791⟩,⟨(R u102 Z2796 102),Z6534,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3816,Z7482,(R u65 Z227 65)⟩,⟨(R u24 Z1079 24),(R (R Z4900 u72 72) u112 112),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2131 u106 106),(R Z5659 u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),Z6685,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,Z4080,Z7707,Z512⟩,⟨(R u90 Z1320 90),(R Z5044 u120 120),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2326,Z6019,Z2326,Z2326⟩,⟨Z3202,Z6837,Z3202,Z3202⟩⟩,⟨⟨Z695,(R Z4340 u103 103),Z695,Z695⟩,⟨Z1510,Z5197,Z1510,Z1510⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6168,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3324,Z7007,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3661,(R Z7334 u92 92),(R u65 Z62 65)⟩,⟨Z951,(R Z4783 u72 72),Z951,Z951⟩,⟨(R u100 Z1858 100),(R Z5396 u103 103),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2860,Z6563,Z2860,Z2860⟩⟩,⟨⟨(R u102 Z283 102),Z3869,Z7619,(R u102 Z283 102)⟩,⟨(R u82 Z1121 82),Z4924,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u42 Z2149 42),(R Z5744 u120 120),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3095,Z6713,Z3095,Z3095⟩⟩,⟨⟨(R u79 Z557 79),(R Z4176 u112 112),Z7732,(R u79 Z557 79)⟩,⟨Z1364,Z5062,Z1364,Z1364⟩,⟨(R u42 Z2361 42),Z6064,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3224,Z6881,Z3224,Z3224⟩⟩,⟨⟨Z717,(R Z4484 u103 103),Z717,Z717⟩,⟨Z1536,Z5236,Z1536,Z1536⟩,⟨(R u113 Z2634 113),Z6290,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,Z7057,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7387,(R u65 Z117 65)⟩,⟨Z979,(R Z4808 u72 72),Z979,Z979⟩,⟨(R u102 Z1906 102),(R Z5440 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2952 113),Z6595,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3914,(R Z7647 u92 92),(R u24 Z356 24)⟩,⟨(R u24 Z1185 24),(R Z4948 u112 112),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2214,(R (R Z5857 u112 112) u120 120),Z2214,Z2214⟩,⟨Z3124,Z6745,Z3124,Z3124⟩⟩,⟨⟨Z606,(R Z4240 u112 112),Z7765,Z606⟩,⟨Z1413,Z5087,Z1413,Z1413⟩,⟨Z2477,Z6096,Z2477,Z2477⟩,⟨(R u127 Z3251 127),Z6929,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4676,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5265 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2683 100),Z6438,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3503,(R Z7108 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z175,Z3765,(R Z7433 u92 92),Z175⟩,⟨Z1051,(R Z4853 u72 72),Z1051,Z1051⟩,⟨(R u102 Z1970 102),(R Z5507 u120 120),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z3002,Z6656,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z450 65),(R Z4005 u72 72),(R Z7681 u92 92),(R u65 Z450 65)⟩,⟨(R u24 Z1201 24),Z4990,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u42 Z2255 42),Z5978,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3165 127),(R Z6818 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4271,Z7833,(R u79 Z647 79)⟩,⟨Z1480,Z5146,Z1480,Z1480⟩,⟨(R u113 Z2530 113),Z6134,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),(R Z6981 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4734 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5315,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6488 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3575,Z7127,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7169,(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z4766 u72 72),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5361,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2801 u120 120),Z6539,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z244,Z3828,(R Z7568 u92 92),Z244⟩,⟨Z1086,Z4904,Z1086,Z1086⟩,⟨(R u42 Z2137 42),(R Z5699 u120 120),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3062 127),Z6695,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4108 u112 112),Z7719,(R u15 Z519 15)⟩,⟨(R u90 Z1324 90),Z5049,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2343,Z6024,Z2343,Z2343⟩,⟨Z3210,Z6846,Z3210,Z3210⟩⟩,⟨⟨Z704,(R Z4360 u120 120),Z704,Z704⟩,⟨Z1520,(R Z5204 u112 112),Z1520,Z1520⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6250,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3351,Z7026,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3668,(R Z7341 u92 92),(R u82 (R u65 Z67 65) 82)⟩,⟨Z962,(R Z4788 u72 72),Z962,Z962⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5407,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u24 Z2877 24),Z6568,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z294 u72 72),Z3876,Z7629,(R Z294 u72 72)⟩,⟨(R u24 Z1132 24),Z4931,(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u42 Z2153 42),(R Z5749 u112 112),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3100,Z6721,Z3100,Z3100⟩⟩,⟨⟨Z579,Z4189,Z7744,Z579⟩,⟨(R Z1389 u92 92),Z5071,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2383 102),Z6070,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3228,Z6890,Z3228,Z3228⟩⟩,⟨⟨Z721,(R Z4504 u120 120),Z721,Z721⟩,⟨Z1540,(R Z5244 u120 120),Z1540,Z1540⟩,⟨Z2647,Z6312,Z2647,Z2647⟩,⟨Z3434,Z7067,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3732,Z7395,(R u65 Z128 65)⟩,⟨(R u24 Z989 24),(R Z4812 u72 72),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5460 u112 112),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2958 113),Z6600,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,(R Z3958 u112 112),(R Z7651 u92 92),Z406⟩,⟨(R u24 Z1189 24),Z4953,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2237,(R Z5864 u112 112),Z2237,Z2237⟩,⟨(R u63 Z3128 63),Z6768,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z615 u92 92),Z4248,Z7783,(R Z615 u92 92)⟩,⟨(R Z1420 u26 26),Z5116,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2510 49),Z6108,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),Z6941,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4688,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1606,(R (R Z5289 u103 103) u120 120),Z1606,Z1606⟩,⟨(R u100 Z2693 100),(R Z6454 u92 92),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3524,(R Z7113 u92 92),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3773,Z7441,(R u100 Z182 100)⟩,⟨Z1058,(R Z4857 u72 72),Z1058,Z1058⟩,⟨(R Z1999 u40 40),Z5603,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z3012 u106 106),Z6664,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z460,(R Z4028 u72 72),(R Z7685 u92 92),Z460⟩,⟨(R Z1259 u26 26),Z5000,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u100 Z2276 100),Z5991,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3182,(R Z6823 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z658 79),Z4296,Z7837,(R u79 Z658 79)⟩,⟨Z1493,(R Z5183 u112 112),Z1493,Z1493⟩,⟨(R u113 Z2535 113),Z6140,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3273 63),Z6987,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4739 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5324 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2755,Z6496,Z2755,Z2755⟩,⟨Z3582,Z7134,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,Z7151,(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R (R Z4748 u72 72) u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5344 u103 103),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2776 u38 38),Z6516,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3797,Z7456,(R u1 Z200 1)⟩,⟨(R Z1070 u81 81),(R (R Z4891 u72 72) u120 120),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u42 Z2087 42),(R (R Z5628 u103 103) u112 112),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z3025 63),Z6675,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4048 u72 72),Z7692,(R u90 Z488 90)⟩,⟨(R u90 Z1267 90),(R Z5009 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2295,Z5999,Z2295,Z2295⟩,⟨Z3195,(R Z6828 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z676,Z4305,Z7845,Z676⟩,⟨Z1499,(R Z5189 u112 112),Z1499,Z1499⟩,⟨(R u49 Z2543 49),Z6155,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z6992,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3641,Z7302,(R (R u65 Z34 65) u81 81)⟩,⟨Z938,(R Z4773 u72 72),Z938,Z938⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5369 u112 112),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u63 Z2820 63),Z6554,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z268,Z3858,Z7583,Z268⟩,⟨(R u82 Z1107 82),Z4916,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u42 Z2142 42),(R Z5705 u120 120),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨Z3085,Z6703,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z543 79),Z4128,Z7725,(R u79 Z543 79)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5054 u120 120),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u42 Z2349 42),Z6038,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3217,Z6871,Z3217,Z3217⟩⟩,⟨⟨Z710,(R Z4440 u103 103),Z710,Z710⟩,⟨Z1529,Z5210,Z1529,Z1529⟩,⟨(R u49 Z2610 49),Z6274,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3359,Z7031,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,Z7356,(R u1 Z89 1)⟩,⟨(R Z967 u81 81),(R (R Z4796 u72 72) u120 120),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1885,(R Z5413 u112 112),Z1885,Z1885⟩,⟨(R u49 Z2921 49),Z6584,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3882,(R Z7639 u92 92),(R u15 Z309 15)⟩,⟨(R Z1176 u88 88),Z4937,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2159 42),(R (R Z5828 u103 103) u112 112),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3114,Z6730,Z3114,Z3114⟩⟩,⟨⟨Z588,Z4208,Z7757,Z588⟩,⟨Z1400,Z5077,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6087,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),Z6897,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4544 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u90 Z1545 90),(R Z5255 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2669,(R Z6404 u92 92),Z2669,Z2669⟩,⟨Z3458,Z7079,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z152,Z3758,Z7422,Z152⟩,⟨(R u82 Z1012 82),(R Z4836 u72 72),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5497,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨Z2976,Z6618,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z426 1),(R Z3984 u72 72),(R Z7664 u92 92),(R u1 Z426 1)⟩,⟨(R u24 Z1194 24),Z4964,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u42 Z2243 42),(R Z5872 u120 120),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3151 127),(R Z6781 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4255,Z7793,(R u15 Z620 15)⟩,⟨Z1456,(R Z5134 u112 112),Z1456,Z1456⟩,⟨(R u49 Z2521 49),(R Z6124 u92 92),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3260 127),(R Z6971 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4712 u112 112) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5307 u112 112) u120 120),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2717 49),(R Z6474 u92 92),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3553,Z7118,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3604,Z7161,(R u1 Z9 1)⟩,⟨(R (R Z810 u72 72) u112 112),(R Z4752 u72 72),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R Z1787 u36 36),(R Z5349 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u102 Z2787 102),Z6524,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3811,Z7478,(R u65 Z221 65)⟩,⟨(R Z1075 u81 81),(R Z4897 u72 72),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2122,(R Z5650 u120 120),Z2122,Z2122⟩,⟨(R u127 Z3045 127),Z6682,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z499 90),Z4064,Z7696,(R u90 Z499 90)⟩,⟨Z1280,(R (R Z5033 u103 103) u120 120),Z1280,Z1280⟩,⟨Z2315,Z6015,Z2315,Z2315⟩,⟨Z3199,Z6834,Z3199,Z3199⟩⟩,⟨⟨Z691,Z4320,Z7849,Z691⟩,⟨Z1504,Z5193,Z1504,Z1504⟩,⟨(R u49 Z2549 49),Z6160,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3320,Z6998,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7329,(R u1 Z40 1)⟩,⟨Z948,(R (R Z4780 u72 72) u112 112),Z948,Z948⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R Z5393 u103 103) u112 112),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u127 Z2847 127),Z6559,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z273 u38 38),Z3863,Z7592,(R Z273 u38 38)⟩,⟨Z1111,Z4920,Z1111,Z1111⟩,⟨(R u42 Z2146 42),(R Z5739 u112 112),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z3091,Z6708,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z551 79),(R Z4160 u103 103),Z7729,(R u79 Z551 79)⟩,⟨Z1345,Z5058,Z1345,Z1345⟩,⟨(R u42 Z2355 42),Z6059,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3221,Z6876,Z3221,Z3221⟩⟩,⟨⟨Z714,(R Z4460 u120 120),Z714,Z714⟩,⟨(R u90 Z1533 90),Z5220,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2624 113),Z6283,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,Z7035,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,Z7365,(R u1 Z104 1)⟩,⟨(R u24 Z976 24),(R Z4801 u72 72),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z1894 u38 38),Z5417,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2943 113),Z6591,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3886,(R Z7643 u92 92),(R u79 Z340 79)⟩,⟨Z1181,(R Z4944 u103 103),Z1181,Z1181⟩,⟨Z2197,(R Z5853 u112 112),Z2197,Z2197⟩,⟨(R Z3121 u92 92),Z6738,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z595,(R Z4224 u103 103),Z7761,Z595⟩,⟨Z1404,(R Z5084 u112 112),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6092,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3248 127),(R Z6920 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4636 u103 103) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5262,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2673 u36 36),Z6428,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3467,Z7104,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3762,(R Z7430 u92 92),(R Z165 u36 36)⟩,⟨Z1027,(R (R Z4846 u72 72) u120 120),Z1027,Z1027⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5504 u112 112),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2992,Z6624,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z441 65),(R Z3992 u72 72),(R Z7678 u92 92),(R u65 Z441 65)⟩,⟨(R u24 Z1198 24),(R Z4987 u112 112),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2249,Z5959,Z2249,Z2249⟩,⟨(R u127 Z3162 127),(R Z6806 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4264,Z7809,(R u15 Z634 15)⟩,⟨Z1470,Z5143,Z1470,Z1470⟩,⟨(R u113 Z2526 113),Z6130,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),(R Z6978 u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4728 u120 120),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1659,(R Z5311 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2732 113),(R Z6484 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3560,Z7124,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z7165,(R u65 Z21 65)⟩,⟨(R u90 (R u82 Z901 82) 90),(R Z4757 u72 72),(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨(R u100 Z1799 100),Z5357,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2797,Z6535,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z232 65),Z3817,Z7485,(R u65 Z232 65)⟩,⟨(R u24 Z1080 24),(R (R Z4901 u72 72) u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2133 u106 106),(R Z5660 u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),Z6688,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4092 u103 103),Z7708,(R u15 Z513 15)⟩,⟨(R u90 Z1321 90),Z5045,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2327,Z6020,Z2327,Z2327⟩,⟨Z3203,Z6838,Z3203,Z3203⟩⟩,⟨⟨Z696,Z4348,Z696,Z696⟩,⟨Z1514,(R Z5200 u103 103),Z1514,Z1514⟩,⟨(R u113 Z2572 113),Z6234,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,Z7008,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3663,(R Z7335 u92 92),(R u65 Z63 65)⟩,⟨Z952,(R Z4784 u72 72),Z952,Z952⟩,⟨(R u100 Z1859 100),(R Z5404 u112 112),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u24 Z2863 24),Z6564,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z290,Z3873,Z7622,Z290⟩,⟨(R Z1126 u88 88),Z4925,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u42 Z2150 42),Z5746,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3096,Z6716,Z3096,Z3096⟩⟩,⟨⟨Z562,(R Z4180 u120 120),Z7736,Z562⟩,⟨Z1366,Z5068,Z1366,Z1366⟩,⟨Z2364,Z6066,Z2364,Z2364⟩,⟨Z3225,Z6883,Z3225,Z3225⟩⟩,⟨⟨Z718,Z4492,Z718,Z718⟩,⟨(R u90 Z1537 90),(R Z5239 u103 103),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2635 113),Z6292,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,Z7058,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,Z7389,(R u65 Z118 65)⟩,⟨Z980,(R (R Z4809 u72 72) u112 112),Z980,Z980⟩,⟨(R Z1923 u103 103),Z5443,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2953 113),Z6596,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3922,(R Z7648 u92 92),(R u24 Z359 24)⟩,⟨(R u24 Z1186 24),(R Z4949 u120 120),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2217,(R Z5858 u112 112),Z2217,Z2217⟩,⟨(R u63 Z3125 63),Z6746,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4241 u120 120),Z7766,(R Z612 u92 92)⟩,⟨Z1414,Z5091,Z1414,Z1414⟩,⟨(R Z2478 u40 40),Z6099,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),(R Z6934 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4680 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5266,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2687 100),Z6440,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3505,(R Z7109 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3767,Z7438,(R u100 Z176 100)⟩,⟨Z1052,(R Z4854 u72 72),Z1052,Z1052⟩,⟨(R u102 Z1975 102),Z5587,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u90 Z3004 90),Z6659,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4007 u72 72),(R Z7682 u92 92),(R u65 Z452 65)⟩,⟨(R u24 Z1202 24),Z4991,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u42 Z2258 42),(R Z5982 u92 92),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u127 Z3166 127),(R Z6819 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4272,Z7834,(R u79 Z648 79)⟩,⟨Z1481,Z5147,Z1481,Z1481⟩,⟨(R u113 Z2531 113),Z6135,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3270 63),Z6982,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4735 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5316,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2745 113),(R Z6492 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,Z7131,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z7170,(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z4768 u72 72),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u100 Z1846 100),Z5362,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2806,Z6540,Z2806,Z2806⟩⟩,⟨⟨Z247,Z3829,(R Z7572 u92 92),Z247⟩,⟨(R u24 Z1090 24),Z4905,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u42 Z2138 42),Z5700,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3063 127),Z6696,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4112 u120 120),Z7720,(R u15 Z525 15)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5050,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2344,Z6026,Z2344,Z2344⟩,⟨Z3211,Z6847,Z3211,Z3211⟩⟩,⟨⟨Z705,Z4364,Z705,Z705⟩,⟨(R Z1522 u26 26),(R Z5205 u120 120),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6254,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3352,Z7027,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3670,(R Z7342 u92 92),(R u82 (R u65 Z69 65) 82)⟩,⟨Z963,(R (R Z4791 u72 72) u103 103),Z963,Z963⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5408 u112 112),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2880 u40 40),Z6570,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z300,Z3878,(R Z7633 u92 92),Z300⟩,⟨Z1155,(R Z4933 u112 112),Z1155,Z1155⟩,⟨(R u42 Z2154 42),(R Z5750 u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3105,Z6726,Z3105,Z3105⟩⟩,⟨⟨Z580,Z4191,Z7746,Z580⟩,⟨(R Z1390 u92 92),Z5072,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2384,Z6071,Z2384,Z2384⟩,⟨Z3229,Z6891,Z3229,Z3229⟩⟩,⟨⟨Z722,Z4512,Z722,Z722⟩,⟨Z1541,Z5245,Z1541,Z1541⟩,⟨Z2652,Z6314,Z2652,Z2652⟩,⟨Z3437,(R Z7070 u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,Z7396,(R u65 Z130 65)⟩,⟨Z990,(R Z4826 u72 72),Z990,Z990⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5461 u120 120),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2961,Z6607,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z408 1),(R Z3962 u120 120),(R Z7655 u92 92),(R u1 Z408 1)⟩,⟨(R u24 Z1190 24),Z4955,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2238,(R Z5865 u112 112),Z2238,Z2238⟩,⟨(R u63 Z3136 63),Z6774,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z616 u92 92),Z4249,Z7786,(R Z616 u92 92)⟩,⟨Z1447,(R Z5124 u120 120),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z6110,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3256 127),Z6943,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4692,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u24 Z1617 24),(R Z5299 u112 112),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2695 u120 120),(R Z6455 u92 92),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3525,(R Z7114 u92 92),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3774,Z7442,(R u100 Z183 100)⟩,⟨Z1063,(R Z4858 u72 72),Z1063,Z1063⟩,⟨(R Z2001 u40 40),(R Z5604 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3018,Z6667,Z3018,Z3018⟩⟩,⟨⟨Z470,(R Z4032 u72 72),(R Z7686 u92 92),Z470⟩,⟨(R Z1260 u26 26),Z5001,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u100 Z2277 100),Z5992,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3184,(R Z6824 u92 92),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z659 79),(R Z4300 u112 112),Z7839,(R u79 Z659 79)⟩,⟨Z1494,(R Z5184 u120 120),Z1494,Z1494⟩,⟨(R u113 Z2537 113),Z6147,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3274 63),Z6988,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4740 u72 72),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5325,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2764,Z6498,Z2764,Z2764⟩,⟨Z3585,Z7135,Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z7158,(R u1 Z6 1)⟩,⟨(R u79 Z785 79),(R Z4749 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1765,Z5346,Z1765,Z1765⟩,⟨(R Z2777 u38 38),Z6519,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3799,Z7459,(R u1 Z201 1)⟩,⟨(R Z1071 u81 81),(R Z4892 u72 72),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u42 Z2089 42),(R Z5640 u120 120),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z3031 63),Z6676,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4052,Z7693,(R u90 Z491 90)⟩,⟨(R u90 Z1268 90),Z5010,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2300,Z6008,Z2300,Z2300⟩,⟨Z3196,Z6829,Z3196,Z3196⟩⟩,⟨⟨Z688,Z4307,Z7846,Z688⟩,⟨Z1500,(R Z5190 u120 120),Z1500,Z1500⟩,⟨(R u49 Z2544 49),Z6156,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z6995,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7304,(R u1 Z36 1)⟩,⟨Z939,(R (R Z4776 u72 72) u103 103),Z939,Z939⟩,⟨(R u100 Z1852 100),(R Z5370 u120 120),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u63 Z2823 63),Z6555,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z270 u38 38),Z3859,Z7584,(R Z270 u38 38)⟩,⟨(R u82 Z1108 82),(R Z4917 u112 112),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u42 Z2143 42),(R Z5706 u120 120),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨Z3086,Z6704,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z544 79),Z4132,Z7726,(R u79 Z544 79)⟩,⟨Z1341,(R Z5055 u120 120),Z1341,Z1341⟩,⟨Z2351,Z6040,Z2351,Z2351⟩,⟨Z3218,Z6873,Z3218,Z3218⟩⟩,⟨⟨Z711,Z4448,Z711,Z711⟩,⟨Z1530,Z5211,Z1530,Z1530⟩,⟨(R u113 Z2621 113),Z6276,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z7032,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,Z7357,(R u1 Z90 1)⟩,⟨(R Z969 u81 81),(R Z4797 u72 72),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1886,(R Z5414 u112 112),Z1886,Z1886⟩,⟨(R u49 Z2930 49),Z6587,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3883,(R Z7640 u92 92),(R u15 Z314 15)⟩,⟨(R Z1177 u88 88),Z4939,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2162 42),(R (R (R Z5832 u103 103) u112 112) u120 120),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3118,Z6732,Z3118,Z3118⟩⟩,⟨⟨Z590,Z4209,Z7758,Z590⟩,⟨Z1401,(R Z5080 u103 103),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6088,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3239 63),Z6898,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4548,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1546,Z5256,Z1546,Z1546⟩,⟨(R Z2670 u36 36),Z6410,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3460,Z7081,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z158,Z3759,(R Z7423 u92 92),Z158⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z4837 u72 72),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5500 u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u42 Z2977 42),Z6619,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3985 u72 72),(R Z7673 u92 92),(R u65 Z434 65)⟩,⟨(R u24 Z1195 24),Z4965,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u42 Z2245 42),Z5954,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3152 127),Z6782,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4256,Z7796,(R u15 Z621 15)⟩,⟨Z1464,(R Z5135 u120 120),Z1464,Z1464⟩,⟨(R u49 Z2522 49),Z6126,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3263 127),(R Z6972 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4716 u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1655 u92 92),(R Z5308 u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2719 49),(R Z6476 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3555,Z7119,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7162,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4753 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1788 u36 36),Z5350,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2788,Z6528,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z225 65),Z3813,Z7480,(R u65 Z225 65)⟩,⟨Z1076,(R (R (R Z4898 u72 72) u112 112) u120 120),Z1076,Z1076⟩,⟨Z2128,(R Z5651 u120 120),Z2128,Z2128⟩,⟨(R u127 Z3049 127),Z6683,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4072,Z7702,(R u90 Z502 90)⟩,⟨(R Z1287 u81 81),Z5042,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2317,Z6016,Z2317,Z2317⟩,⟨Z3200,Z6835,Z3200,Z3200⟩⟩,⟨⟨Z693,Z4324,Z7850,Z693⟩,⟨Z1508,Z5195,Z1508,Z1508⟩,⟨(R u113 Z2568 113),Z6163,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3322,Z6999,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R Z7332 u92 92),(R u1 Z42 1)⟩,⟨Z949,(R (R Z4781 u72 72) u120 120),Z949,Z949⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5394 u103 103) u120 120),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u127 Z2850 127),Z6560,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z281,Z3866,Z7595,Z281⟩,⟨(R u82 Z1119 82),Z4921,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u42 Z2147 42),(R Z5740 u120 120),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3092,Z6711,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z555 79),Z4168,Z7730,(R u79 Z555 79)⟩,⟨Z1349,Z5060,Z1349,Z1349⟩,⟨Z2358,Z6062,Z2358,Z2358⟩,⟨Z3222,Z6877,Z3222,Z3222⟩⟩,⟨⟨Z715,Z4464,Z715,Z715⟩,⟨Z1534,Z5221,Z1534,Z1534⟩,⟨(R u113 Z2632 113),Z6286,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,Z7036,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,Z7369,(R u65 Z115 65)⟩,⟨(R u24 Z977 24),(R Z4802 u72 72),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1896 u38 38),Z5432,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2946 113),Z6592,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3894 u72 72),(R Z7644 u92 92),(R u79 Z343 79)⟩,⟨(R u24 Z1183 24),Z4946,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2210,Z5855,Z2210,Z2210⟩,⟨(R Z3122 u92 92),Z6742,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨Z602,Z4232,Z7762,Z602⟩,⟨Z1411,(R Z5085 u120 120),Z1411,Z1411⟩,⟨(R Z2475 u40 40),Z6094,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3249 127),Z6921,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4640 u103 103) u120 120),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5263,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2681 100),Z6432,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3498,Z7106,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3763,(R Z7431 u92 92),(R Z166 u36 36)⟩,⟨Z1046,(R Z4847 u72 72),Z1046,Z1046⟩,⟨(R u102 Z1967 102),(R Z5505 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u90 Z2995 90),Z6627,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4000 u72 72),(R Z7679 u92 92),(R u65 Z447 65)⟩,⟨(R u24 Z1199 24),(R Z4988 u120 120),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2252,Z5966,Z2252,Z2252⟩,⟨(R u127 Z3163 127),Z6807,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4268,Z7814,(R u79 Z645 79)⟩,⟨Z1471,(R Z5144 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2527 113),Z6131,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R Z6979 u92 92),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4732,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5312,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6486 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3561,Z7125,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7166,(R u65 Z23 65)⟩,⟨(R u90 (R u82 Z904 82) 90),(R (R Z4764 u72 72) u112 112),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u100 Z1800 100),(R Z5359 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2798 102),Z6536,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,Z7486,(R u65 Z237 65)⟩,⟨Z1084,(R (R Z4902 u72 72) u120 120),Z1084,Z1084⟩,⟨(R Z2134 u106 106),Z5661,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),Z6691,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4100,Z7709,(R u15 Z517 15)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R Z5047 u112 112),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2328,Z6022,Z2328,Z2328⟩,⟨Z3208,Z6842,Z3208,Z3208⟩⟩,⟨⟨Z697,Z4352,Z697,Z697⟩,⟨Z1515,Z5202,Z1515,Z1515⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6242,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3326,Z7022,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3665,(R Z7338 u92 92),(R u82 (R u65 Z64 65) 82)⟩,⟨Z960,(R Z4786 u72 72),Z960,Z960⟩,⟨(R u100 Z1860 100),(R Z5405 u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u24 Z2866 24),Z6566,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u102 Z291 102),Z3874,Z7624,(R u102 Z291 102)⟩,⟨Z1129,Z4926,Z1129,Z1129⟩,⟨(R u42 Z2151 42),(R (R Z5747 u112 112) u120 120),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3097,(R Z6719 u92 92),Z3097,Z3097⟩⟩,⟨⟨Z565,Z4184,Z7737,Z565⟩,⟨Z1367,(R Z5069 u112 112),Z1367,Z1367⟩,⟨(R u42 Z2367 42),Z6067,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3226,Z6886,Z3226,Z3226⟩⟩,⟨⟨Z719,Z4496,Z719,Z719⟩,⟨(R u90 Z1538 90),Z5241,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2636 113),Z6310,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,Z7062,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3727,Z7390,(R u65 Z126 65)⟩,⟨(R u24 Z987 24),(R (R Z4810 u72 72) u120 120),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5450 u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2955 113),Z6598,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3926,(R Z7649 u92 92),(R u24 Z365 24)⟩,⟨(R u24 Z1187 24),Z4950,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2218,(R Z5859 u112 112),Z2218,Z2218⟩,⟨(R u63 Z3126 63),Z6747,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z613,(R Z4243 u120 120),Z7767,Z613⟩,⟨(R Z1415 u26 26),(R Z5098 u112 112),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2479 u40 40),Z6100,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3253 127),Z6935,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4681 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5267,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2688,Z6444,Z2688,Z2688⟩,⟨Z3517,(R Z7110 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3769,Z7439,(R u100 Z177 100)⟩,⟨Z1053,(R (R Z4855 u72 72) u112 112),Z1053,Z1053⟩,⟨Z1989,(R Z5595 u120 120),Z1989,Z1989⟩,⟨(R u90 Z3006 90),Z6660,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z455,(R Z4008 u72 72),(R Z7683 u92 92),Z455⟩,⟨(R u24 Z1204 24),Z4997,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2261,Z5986,Z2261,Z2261⟩,⟨Z3175,(R Z6820 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R Z4284 u103 103),Z7835,(R u79 Z656 79)⟩,⟨Z1482,(R (R Z5168 u103 103) u112 112),Z1482,Z1482⟩,⟨(R u113 Z2532 113),Z6136,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3271 63),Z6983,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4736 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5322,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,Z6494,Z2750,Z2750⟩,⟨Z3579,Z7132,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3633,Z7171,(R u65 Z28 65)⟩,⟨(R u82 (R Z913 u81 81) 82),(R Z4769 u72 72),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u100 Z1848 100),(R Z5365 u103 103),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2811 63),Z6548,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z249,Z3830,(R Z7573 u92 92),Z249⟩,⟨(R u24 Z1091 24),Z4906,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u42 Z2139 42),Z5701,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3068,Z6700,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z530 15),Z4116,Z7722,(R u15 Z530 15)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z5051 u112 112) u120 120),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2345,Z6027,Z2345,Z2345⟩,⟨Z3212,Z6854,Z3212,Z3212⟩⟩,⟨⟨Z706,Z4368,Z706,Z706⟩,⟨(R Z1526 u26 26),Z5206,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2594,Z6256,Z2594,Z2594⟩,⟨Z3353,Z7028,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,Z7348,(R u65 Z70 65)⟩,⟨(R Z964 u81 81),(R Z4793 u72 72),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u100 Z1864 100),Z5410,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2912,Z6571,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),Z3879,(R Z7634 u92 92),(R u15 Z302 15)⟩,⟨Z1167,(R Z4934 u120 120),Z1167,Z1167⟩,⟨(R u42 Z2155 42),(R Z5751 u120 120),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3108,Z6727,Z3108,Z3108⟩⟩,⟨⟨Z581,Z4192,Z7754,Z581⟩,⟨(R Z1392 u92 92),Z5073,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2394 102),Z6080,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3232 63),Z6892,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z723,(R Z4540 u112 112),Z723,Z723⟩,⟨Z1542,Z5246,Z1542,Z1542⟩,⟨Z2658,Z6328,Z2658,Z2658⟩,⟨Z3451,Z7071,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3735,Z7413,Z139⟩,⟨(R u82 Z999 82),(R Z4827 u72 72),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u102 Z1955 102),Z5462,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2965,Z6608,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z411 1),(R Z3976 u72 72),(R Z7657 u92 92),(R u1 Z411 1)⟩,⟨(R u24 Z1191 24),Z4960,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2240,(R Z5867 u120 120),Z2240,Z2240⟩,⟨(R u63 Z3138 63),Z6776,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4251,Z7788,(R Z617 u92 92)⟩,⟨Z1452,Z5125,Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6112,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),Z6944,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4696 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,(R Z5300 u120 120),Z1629,Z1629⟩,⟨Z2700,(R Z6456 u92 92),Z2700,Z2700⟩,⟨Z3536,(R Z7115 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3793,Z7443,(R u100 Z187 100)⟩,⟨Z1064,(R (R (R Z4879 u72 72) u103 103) u112 112),Z1064,Z1064⟩,⟨(R Z2002 u40 40),(R Z5605 u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3019 63),Z6668,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4036 u72 72) u112 112),(R Z7687 u92 92),(R u42 Z472 42)⟩,⟨(R u90 Z1262 90),Z5006,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2278,Z5994,Z2278,Z2278⟩,⟨Z3186,(R Z6825 u92 92),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z660 79),(R Z4301 u120 120),Z7840,(R u79 Z660 79)⟩,⟨Z1495,Z5186,Z1495,Z1495⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6148,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3291 127),Z6989,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4745 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1712,Z5326,Z1712,Z1712⟩,⟨Z2768,Z6512,Z2768,Z2768⟩,⟨Z3586,Z7136,Z3586,Z3586⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36260 ok36260)
