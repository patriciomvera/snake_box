import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s30618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 9002893894868871446548) (lf 57349)) (node (lf 88859811120685952419553314) (lf 8043708236831480463376) (lf 9003074071839315427408) (lf 88859811120685952419553314)) (node (lf 6241738765) (lf 8043744299713359953998) (lf 6241738765) (lf 6241738765)) (node (lf 68727329415253) (lf 909834883244310596) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 79174032212100) (lf 107215269134364) (lf 8707745998485074772004) (lf 79174032212100)) (node (lf 26941189333009) (lf 105561169854488) (lf 26941189333009) (lf 26941189333009)) (node (lf 5704933397) (lf 666609717040283660) (lf 5704933397) (lf 5704933397)) (node (lf 9445872513899808129212) (lf 8707493781512778776584) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3422740499) (lf 1008913531129298998) (lf 828760191729549360) (lf 3422740499)) (node (lf 35737953558569) (lf 819750793317302312) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439131) (lf 1062930883168428052) (lf 121510733439131) (lf 121510733439131)) (node (lf 3408153) (lf 8707809033486695284744) (lf 3408153) (lf 3408153))) (node (node (lf 51131384569877) (lf 819734300642705424) (lf 8707854092572713254962) (lf 51131384569877)) (node (lf 96716463925156082222497824) (lf 9298023799943902789678) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990851) (lf 1062954526829281322) (lf 1990851) (lf 1990851)) (node (lf 3260741) (lf 8117477196528920117260) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597575) (lf 837759150552727568) (lf 9003001981259928535060) (lf 1597575)) (node (lf 31338833158153) (lf 1134986279257047056) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929432590) (lf 9298167936022699835476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554908754132) (lf 1099000917779185732) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1140957195) (lf 105564055535656) (lf 8707628905994274553894) (lf 1140957195)) (node (lf 1089973376620322978) (lf 1008926169741606936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 1004410478438940684) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056415) (lf 7674584199774221926408) (lf 2056415) (lf 2056415))) (node (node (lf 29139004497941) (lf 927847087293972544) (lf 882808885621522480) (lf 29139004497941)) (node (lf 12886417590) (lf 8053489704) (lf 12886417590) (lf 12886417590)) (node (lf 68725718605853) (lf 882795693293994020) (lf 68725718605853) (lf 68725718605853)) (node (lf 3260709) (lf 7231862344203410636812) (lf 3260709) (lf 3260709))) (node (node (lf 1319055) (lf 963849490866077712) (lf 7674755362948341383224) (lf 1319055)) (node (lf 1630403) (lf 954865381221548084) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 129755190755376) (lf 16846266603) (lf 16846266603)) (node (lf 3539279) (lf 7674584206371291693076) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630683653) (lf 1134996725959720976) (lf 828752495148138532) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 116553870016536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6510223377) (lf 666607518017028104) (lf 6510223377) (lf 6510223377)) (node (lf 8255135803) (lf 1062972121162809418) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745239183) (lf 954870335063883822) (lf 7674674288259443916838) (lf 11745239183)) (node (lf 64325524332597) (lf 100059182432284) (lf 64325524332597) (lf 64325524332597)) (node (lf 1098999269653250196) (lf 1099000914021089292) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249050817) (lf 828737101985349640) (lf 17249050817) (lf 17249050817))) (node (node (lf 14228299908) (lf 1008919577168183374) (lf 945870276460675120) (lf 14228299908)) (node (lf 7010609527555859234970) (lf 105561169854504) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520916) (lf 1062972118612672548) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3309867) (lf 936825693676109836) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 6715398548333900709904) (lf 9002893916859104002108) (lf 4362346525)) (node (lf 963883583311200390) (lf 119854821228596) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449927727) (lf 1062954527366152242) (lf 7449927727) (lf 7449927727)) (node (lf 3318163) (lf 936830091722620948) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 119859854393368) (lf 9002812838871671652388) (lf 9597689991)) (node (lf 129754989887628) (lf 123151745187864) (lf 129754989887628) (lf 129754989887628)) (node (lf 102158438020456222074355730) (lf 891787499385962504) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 114852675792889672658288700) (lf 1062970465587028060) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 82209907429036952849072140) (lf 113262784528436) (lf 8707854085975643488294) (lf 82209907429036952849072140)) (node (lf 101717107957911) (lf 954876376337989660) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510272537) (lf 882786897200971796) (lf 6510272537) (lf 6510272537)) (node (lf 3293449) (lf 7674674271766769500168) (lf 3293449) (lf 3293449))) (node (node (lf 84626873552489231146975240) (lf 117660831383638) (lf 7453367409167124955186) (lf 84626873552489231146975240)) (node (lf 11658900736126696718364) (lf 123153356161064) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1153045214564942032) (lf 1062940778773078054) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359035) (lf 7231970430594467725324) (lf 3359035) (lf 3359035))) (node (node (lf 1351843) (lf 819734305072136208) (lf 8707800059272789360708) (lf 1351843)) (node (lf 129207314800843) (lf 7822347334334842257472) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 1099000916973879352) (lf 7852679251) (lf 7852679251)) (node (lf 3178869) (lf 7748461254658811691028) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 90119) (lf 3506559) (lf 7674755343157132083220) (lf 90119)) (node (lf 819750800901554310) (lf 7896161305839299887120) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5436383245) (lf 8265123242996786741326) (lf 5436383245) (lf 5436383245)) (node (lf 68727597867061) (lf 1004417079266902084) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5033517067) (lf 119857706909724) (lf 7674755351953225105444) (lf 5033517067)) (node (lf 1369121227842846736) (lf 981897974504865816) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 64327135158341) (lf 1004392886252634124) (lf 64327135158341) (lf 64327135158341)) (node (lf 1056879) (lf 6567707497755597504520) (lf 1056879) (lf 1056879))) (node (node (lf 10403094675) (lf 864793393975787578) (lf 990889780730806320) (lf 10403094675)) (node (lf 66524279136297) (lf 963865983540641832) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410684874907) (lf 860278799299035172) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 666609713886167052) (lf 3440925) (lf 3440925))) (node (node (lf 85837127663781805736280076) (lf 954842291477086224) (lf 7674692312553558081592) (lf 85837127663781805736280076)) (node (lf 106115557171361) (lf 8265096203806836424750) (lf 106115557171361) (lf 106115557171361)) (node (lf 7315693637) (lf 105015708942384) (lf 7315693637) (lf 7315693637)) (node (lf 3211591) (lf 8117504218126684389388) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 927831143100301328) (lf 6789149506826970382372) (lf 1335443)) (node (lf 10920724719606218129416) (lf 113254932381720) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 131405532717255) (lf 1008923972329013334) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 990900776048754758) (lf 8121147447) (lf 8121147447))) (node (node (lf 9887580933094851559428) (lf 123156241842216) (lf 882796790993518630) (lf 9887580933094851559428)) (node (lf 33538930286643) (lf 3489988636) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704470319301) (lf 1004413776973873164) (lf 134704470319301) (lf 134704470319301)) (node (lf 1958111) (lf 9002749773083725561864) (lf 1958111) (lf 1958111))) (node (node (lf 46732801187861) (lf 981890282822516800) (lf 990895278289027120) (lf 46732801187861)) (node (lf 1573049) (lf 100063611633704) (lf 1573049) (lf 1573049)) (node (lf 6510321693) (lf 1004411579561197604) (lf 6510321693) (lf 6510321693)) (node (lf 3211559) (lf 7748371178268217606156) (lf 3211559) (lf 3211559))) (node (node (lf 1269903) (lf 783705503087001616) (lf 8707800052675719594040) (lf 1269903)) (node (lf 11953940565910645915652) (lf 954868679756480564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943787) (lf 1004403883919212594) (lf 16040943787) (lf 16040943787)) (node (lf 3293523) (lf 747678905225494548) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11074084997) (lf 95668450738200) (lf 909817289648767012) (lf 11074084997)) (node (lf 12684976269) (lf 8053391384) (lf 12684976269) (lf 12684976269)) (node (lf 15101206735) (lf 738665112055087112) (lf 15101206735) (lf 15101206735)) (node (lf 16980598971) (lf 990906273606893648) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222791) (lf 1008913530592428078) (lf 7453331373773036159014) (lf 11745222791)) (node (lf 33538661720085) (lf 123151745187868) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839052823) (lf 1004393986301149204) (lf 5839052823) (lf 5839052823)) (node (lf 3162371) (lf 936823494652854280) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 1135020366734786638) (lf 1062964968028782640) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 113257751363624) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 105014500917286) (lf 1826911) (lf 1826911)) (node (lf 3162419) (lf 6936777489418304241676) (lf 3162419) (lf 3162419))) (node (node (lf 6509830169) (lf 7895990169053459496976) (lf 8707773033276978577468) (lf 6509830169)) (node (lf 1712327) (lf 864791192066850870) (lf 1712327) (lf 1712327)) (node (lf 1958063) (lf 860290895269298232) (lf 1958063) (lf 1958063)) (node (lf 3473761) (lf 6789203541226405904404) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 13087211544) (lf 7453313358275015016484) (lf 13355835527)) (node (lf 61026049810471) (lf 954863182198259736) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361361107) (lf 936823495659749384) (lf 133605361361107) (lf 133605361361107)) (node (lf 139105067245757) (lf 1099008064269221996) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 114908697059469) (lf 119857706909748) (lf 6789203553321033809962) (lf 114908697059469)) (node (lf 135802102669463) (lf 113257751363612) (lf 135802102669463) (lf 135802102669463)) (node (lf 8120868889) (lf 1004411578487455764) (lf 8120868889) (lf 8120868889)) (node (lf 3260685) (lf 8707709954294892953608) (lf 3260685) (lf 3260685))) (node (node (lf 3959660571) (lf 1008926176385433690) (lf 8707746006181656166450) (lf 3959660571)) (node (lf 16980123837) (lf 837765192095268910) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564843680) (lf 1099000915765919782) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244349) (lf 7748479264659274694668) (lf 3244349) (lf 3244349))) (node (node (lf 1351717) (lf 8264979093723850162192) (lf 9002956971651933814852) (lf 1351717)) (node (lf 981897982089117834) (lf 927847084408291392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577896691) (lf 936852082962071612) (lf 16577896691) (lf 16577896691)) (node (lf 3375481) (lf 7231970434992514236436) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 89619861536784) (lf 9002920916466635718676) (lf 1106053)) (node (lf 26940786663461) (lf 8043744265628499492880) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315628101) (lf 9298167932724164952142) (lf 7315628101) (lf 7315628101)) (node (lf 68727329169461) (lf 990899682979577924) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624254603) (lf 123158389325852) (lf 8117504231320823922724) (lf 13624254603)) (node (lf 32439284424723) (lf 963886874261880856) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852499029) (lf 122604942131212) (lf 7852499029) (lf 7852499029)) (node (lf 115457138689183988937637950) (lf 7674512142180183867400) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161207443) (lf 954870335869190202) (lf 882806686598234160) (lf 14161207443)) (node (lf 66524816023605) (lf 100059182432296) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029609626) (lf 105014366699556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3359007) (lf 7453151215494289850380) (lf 3359007) (lf 3359007))) (node (node (lf 778273) (lf 1134986279256260624) (lf 7453367412465659838520) (lf 778273)) (node (lf 1153027620231151776) (lf 8265123225404600696878) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6778560549) (lf 107764957872176) (lf 6778560549) (lf 6778560549)) (node (lf 3342663) (lf 9003074034455920082956) (lf 3342663) (lf 3342663)))) (node (node (node (lf 872488965) (lf 963859940119330832) (lf 8117315080136474017828) (lf 872488965)) (node (lf 10994520702000933650442) (lf 8053293080) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8191291231262545068174) (lf 9298167939321234718810) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 135805928128694) (lf 1099000917913403462) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 1171471) (lf 138551552344104) (lf 1062940778772693030) (lf 1171471)) (node (lf 33538661834789) (lf 119852807553052) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330671253) (lf 945832893937762316) (lf 121510330671253) (lf 121510330671253)) (node (lf 8658067577) (lf 6936723444023752441864) (lf 8658067577) (lf 8658067577))) (node (node (lf 83418980840614172431630340) (lf 107215269593152) (lf 990899676335603760) (lf 83418980840614172431630340)) (node (lf 94902964506261946789871642) (lf 963872580610506792) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556701) (lf 936838888822538276) (lf 68725718556701) (lf 68725718556701)) (node (lf 3375401) (lf 7674593209172499939340) (lf 3375401) (lf 3375401))) (node (node (lf 1564823) (lf 864770297587630096) (lf 9002956965054864048184) (lf 1564823)) (node (lf 56630687948871) (lf 113257751363636) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234301610) (lf 882803389875388466) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277145) (lf 9002758786880050085908) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221601413) (lf 107214866432024) (lf 1062939679261065252) (lf 13221601413)) (node (lf 15906349221) (lf 954858784151683096) (lf 15906349221) (lf 15906349221)) (node (lf 15101206673) (lf 122604673695752) (lf 15101206673) (lf 15101206673)) (node (lf 16846250171) (lf 1098992666073096272) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187857) (lf 1135014320159031342) (lf 7453367402570055188518) (lf 1187857)) (node (lf 93091568025198314593337364) (lf 864793387331960860) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917328870719638) (lf 122605479002132) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3285391) (lf 6936777487219280986120) (lf 3285391) (lf 3285391))) (node (node (lf 14429905047) (lf 1008922875703066708) (lf 6936804531906789441586) (lf 14429905047)) (node (lf 68723839311931) (lf 1135023662652096552) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 860288695038050342) (lf 778319) (lf 778319)) (node (lf 3309875) (lf 9002812825677532119052) (lf 3309875) (lf 3309875))) (node (node (lf 12953329809) (lf 9297942718657935556624) (lf 9002947960054632546364) (lf 12953329809)) (node (lf 14027366537) (lf 8265123229802647207990) (lf 14027366537) (lf 14027366537)) (node (lf 1958125) (lf 1004410481391730744) (lf 1958125) (lf 1958125)) (node (lf 3162467) (lf 7674647256766074994708) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1122313) (lf 95668450738204) (lf 9002839860469435924516) (lf 1122313)) (node (lf 96218744414351) (lf 954865381221548056) (lf 96218744414351) (lf 96218744414351)) (node (lf 8043744303020015894674) (lf 990866691188293640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141304224719037) (lf 6051162634893771505672) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 720655664502898824) (lf 138549404860468) (lf 7231952432688632627242) (lf 720655664502898824)) (node (lf 9076653869361651925142) (lf 981902372551442460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549304248285167640) (lf 936830092729516052) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3457297) (lf 9002893888271801679880) (lf 3457297) (lf 3457297))) (node (node (lf 14698111123) (lf 123158389522528) (lf 9002902918560800620594) (lf 14698111123)) (node (lf 516151) (lf 95665565106222) (lf 516151) (lf 516151)) (node (lf 827427) (lf 1004400584847409194) (lf 827427) (lf 827427)) (node (lf 3440961) (lf 7453367388276404027404) (lf 3440961) (lf 3440961))) (node (node (lf 88255274414891845003001860) (lf 7822284257551779889168) (lf 8117504250012521594950) (lf 88255274414891845003001860)) (node (lf 5436432453) (lf 963875881427320896) (lf 5436432453) (lf 5436432453)) (node (lf 16577880275) (lf 1062954528037240892) (lf 16577880275) (lf 16577880275)) (node (lf 3506553) (lf 8117414150532183326740) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597573) (lf 89619861667856) (lf 9002947938064399990804) (lf 1597573)) (node (lf 26940786663433) (lf 8265123208911926280208) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 963886876543598676) (lf 1695823) (lf 1695823)) (node (lf 139104664576213) (lf 1062957271447494724) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13624369291) (lf 95668450738216) (lf 9002956954059747770404) (lf 13624369291)) (node (lf 133603213631667) (lf 981902372551442456) (lf 133603213631667) (lf 133603213631667)) (node (lf 7852433429) (lf 1004403881369075724) (lf 7852433429) (lf 7852433429)) (node (lf 2105567) (lf 738665108900970504) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 1008913531397734458) (lf 945857082320945200) (lf 1220629)) (node (lf 35737953443865) (lf 116553870114856) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057755) (lf 1004403882979688484) (lf 68725987057755) (lf 68725987057755)) (node (lf 3522847) (lf 6125057699778824273932) (lf 3522847) (lf 3522847))) (node (node (lf 778255) (lf 819734300642738192) (lf 8707746009480191049784) (lf 778255)) (node (lf 581699) (lf 864791188308672564) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 114362027737136) (lf 1925227) (lf 1925227)) (node (lf 3359055) (lf 6789140490831622602772) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1409392645) (lf 1008913528579162128) (lf 6789167521225479897124) (lf 1409392645)) (node (lf 11745452171) (lf 100059182333976) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 134153237332063) (lf 1712209) (lf 1712209)) (node (lf 2056315) (lf 990902975072010314) (lf 2056315) (lf 2056315))) (node (node (lf 5301723143) (lf 864786796906020910) (lf 8707664934791293583398) (lf 5301723143)) (node (lf 64324987412517) (lf 95661001654300) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 1062926485121916940) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8658034753) (lf 8707610875103090622472) (lf 8658034753) (lf 8658034753))) (node (node (lf 116558232961156) (lf 954876383787122766) (lf 1062958370958917680) (lf 116558232961156)) (node (lf 103916399648923) (lf 927847081589604392) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766869) (lf 1004418176631062564) (lf 139103053766869) (lf 139103053766869)) (node (lf 3162411) (lf 828739301008605196) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 1008885487810969616) (lf 7674728343549600366652) (lf 8191210140627507527822)) (node (lf 12027736550504384708614) (lf 1008923970718318644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941739) (lf 936846585403932722) (lf 1941739) (lf 1941739)) (node (lf 3440987) (lf 801722100888240148) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1105927) (lf 116559171977240) (lf 7231925407792333471780) (lf 1105927)) (node (lf 129754989936804) (lf 100059182432280) (lf 129754989936804) (lf 129754989936804)) (node (lf 102158438020456222141603906) (lf 860290892048072712) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329366109) (lf 1062964968028889170) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 44531361882121) (lf 107214866432052) (lf 8117477210822571278374) (lf 44531361882121)) (node (lf 93696104730989123407855638) (lf 954868679756480540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272597) (lf 1004403881905946644) (lf 6510272597) (lf 6510272597)) (node (lf 3178761) (lf 9002812823478508863496) (lf 3178761) (lf 3178761))) (node (node (lf 1677893641) (lf 981902379597906006) (lf 7674692309255023198258) (lf 1677893641)) (node (lf 35738221977629) (lf 1135024762163740712) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 1004411579695415334) (lf 1827023) (lf 1827023)) (node (lf 3408183) (lf 7674674273965792755724) (lf 3408183) (lf 3408183))) (node (node (lf 303139) (lf 1008885487811067920) (lf 8117477227315245695044) (lf 303139)) (node (lf 1663051) (lf 8265069188806141919290) (lf 1663051) (lf 1663051)) (node (lf 2105553) (lf 1004418177973239864) (lf 2105553) (lf 2105553)) (node (lf 3244397) (lf 7231952420594004721684) (lf 3244397) (lf 3244397)))) (node (node (node (lf 9740061023700435124228) (lf 107214597963804) (lf 7453367401470543560740) (lf 9740061023700435124228)) (node (lf 1071961176664260774) (lf 954868679756480536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 1098983321566609416) (lf 1744981) (lf 1744981)) (node (lf 139104664395965) (lf 7231754255613330292744) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 936836693155217544) (lf 864791194952532022) (lf 7674728333653995716650) (lf 936836693155217544)) (node (lf 35737953558581) (lf 1135026961187029020) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961242) (lf 1004418175557320724) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227925) (lf 7748569334452799012872) (lf 3227925) (lf 3227925))) (node (node (lf 981886983751221386) (lf 79166716444688) (lf 8707800049377184710706) (lf 981886983751221386)) (node (lf 1564855) (lf 7822284274044454305838) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 882810541734133802) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 8707745985290935238668) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 864770301345923088) (lf 9003074068540780544074) (lf 30239724216359)) (node (lf 6241738821) (lf 7896161339924160348238) (lf 6241738821) (lf 6241738821)) (node (lf 16309182643) (lf 891820491177246788) (lf 16309182643) (lf 16309182643)) (node (lf 3391869) (lf 7674728321559367811092) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 7674737328758622568468) (lf 90117)) (node (lf 88859811084653856798556166) (lf 8265069165716397735952) (lf 9003002015344788996178) (lf 88859811084653856798556166)) (node (lf 7315480589) (lf 8265105228598277226574) (lf 7315480589) (lf 7315480589)) (node (lf 68727329415221) (lf 1004413780731969604) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1138699) (lf 113260637044764) (lf 9002893903664964468772) (lf 1138699)) (node (lf 35737416622097) (lf 1135012667535654936) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132995625029) (lf 1004384090159480844) (lf 51132995625029) (lf 51132995625029)) (node (lf 9335178535360133824700) (lf 6051198663690790535176) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 5570256915) (lf 107214598504502) (lf 846774590507466800) (lf 5570256915)) (node (lf 35737953558553) (lf 837765192095219752) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139083) (lf 1098983322371915796) (lf 138003542139083) (lf 138003542139083)) (node (lf 3424537) (lf 8707854069482969071624) (lf 3424537) (lf 3424537))) (node (node (lf 85835946946058649289785356) (lf 837748699420622864) (lf 9003074055346641010738) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 7822347324439237607470) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 1098971775352168490) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 8707773006888699510796) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1204363) (lf 878304191582781456) (lf 9003074038853966594068) (lf 1204363)) (node (lf 31339370061833) (lf 2684583960) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858300615) (lf 8265123247394833252438) (lf 114912858300615) (lf 114912858300615)) (node (lf 16913440980) (lf 909835982755938374) (lf 16913440980) (lf 16913440980))) (node (node (lf 1946263563) (lf 107215269134376) (lf 801731996492890150) (lf 1946263563)) (node (lf 1089971177395601554) (lf 123153356161048) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785989) (lf 891789698409218060) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023663) (lf 7748371176069194350600) (lf 2023663) (lf 2023663))) (node (node (lf 46731190542357) (lf 927848738507571264) (lf 891816085010481200) (lf 46731190542357)) (node (lf 12886417590) (lf 138546787024936) (lf 12886417590) (lf 12886417590)) (node (lf 6510321749) (lf 1004410480049553444) (lf 6510321749) (lf 6510321749)) (node (lf 3309861) (lf 7305649320498383061004) (lf 3309861) (lf 3309861))) (node (node (lf 1564833) (lf 1008885487810871312) (lf 8707773031077955321912) (lf 1564833)) (node (lf 1663171) (lf 1008908577555300404) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 129749620613168) (lf 15906726091) (lf 15906726091)) (node (lf 3162451) (lf 7748371182666264117268) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630814725) (lf 1134986279256612880) (lf 846766893926055972) (lf 4630814725)) (node (lf 12684976293) (lf 117653515862040) (lf 12684976293) (lf 12684976293)) (node (lf 15101206735) (lf 1004384089891045384) (lf 15101206735) (lf 15101206735)) (node (lf 16980599027) (lf 1098989367538212938) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892722831) (lf 963865988708352046) (lf 8707691956389057855526) (lf 13892722831)) (node (lf 31339638464533) (lf 102258474123292) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 860277698713649172) (lf 1761367) (lf 1761367)) (node (lf 2105569) (lf 846751500763267080) (lf 2105569) (lf 2105569))) (node (node (lf 1237015) (lf 1008919579315667022) (lf 990906273405468720) (lf 1237015)) (node (lf 9224227824150620029098) (lf 1135012667535654952) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138553499295962) (lf 1098983323445657636) (lf 138553499295962) (lf 138553499295962)) (node (lf 3326251) (lf 990868890009862156) (lf 3326251) (lf 3326251))) (node (node (lf 6509830173) (lf 6862972500923845558288) (lf 7453376421863937851452) (lf 6509830173)) (node (lf 14027382981) (lf 123153356161076) (lf 14027382981) (lf 14027382981)) (node (lf 7449731119) (lf 1098983324385181746) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 990873288056373268) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134560903) (lf 123156241842200) (lf 6936804524210208047140) (lf 10134560903)) (node (lf 1433647) (lf 8053489688) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 1004411577682149384) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792889672121417788) (lf 1062972122370768988) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 82209907429036952849072136) (lf 116561319460916) (lf 9003074048749571244070) (lf 82209907429036952849072136)) (node (lf 135802102669491) (lf 963883575726948380) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120885273) (lf 1004410478975811604) (lf 8120885273) (lf 8120885273)) (node (lf 3326217) (lf 8707691939896383438856) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 1135024764781297750) (lf 7674728338052042227762) (lf 1269787)) (node (lf 12953559227) (lf 1135030259721961512) (lf 12953559227) (lf 12953559227)) (node (lf 1013431976714698912) (lf 1062972118746890278) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391803) (lf 7305757406889440149516) (lf 3391803) (lf 3391803))) (node (node (lf 1368227) (lf 9297978747454954586128) (lf 9002947964452679057476) (lf 1368227)) (node (lf 120410416439435) (lf 7896134310629814681664) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 882810542942093372) (lf 7852679219) (lf 7852679219)) (node (lf 3277173) (lf 8117396136133673811988) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 155655) (lf 10939293748) (lf 7748542319452104507412) (lf 155655)) (node (lf 100067236438178) (lf 8265096187314162008080) (lf 100067236438178) (lf 100067236438178)) (node (lf 7315628113) (lf 981897976518230094) (lf 7315628113) (lf 7315628113)) (node (lf 66528305913909) (lf 945863686705791044) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9597722763) (lf 119859854393372) (lf 8117477209723059650596) (lf 9597722763)) (node (lf 1369129474381381648) (lf 1008919572671741976) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 46734814781461) (lf 1004393985764278284) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056863) (lf 6789068426640514777096) (lf 1056863) (lf 1056863))) (node (node (lf 12013707411) (lf 878307492936286266) (lf 1062947375842476080) (lf 12013707411)) (node (lf 66524279136281) (lf 1008901980485435432) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029675210) (lf 747687704472633380) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3473693) (lf 6789068428839538032652) (lf 3473693) (lf 3473693))) (node (node (lf 85837127663780156267462668) (lf 963849490866044944) (lf 8707709980683172020280) (lf 85837127663780156267462668)) (node (lf 141300197728441) (lf 954858786567913518) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693605) (lf 122607894986800) (lf 7315693605) (lf 7315693605)) (node (lf 3227975) (lf 8707800028486463782924) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 927848735286345744) (lf 6936723459416915230756) (lf 1597587)) (node (lf 1400875) (lf 116553869918232) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 9298167937122211463254) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880279) (lf 1004423676470984774) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731940491) (lf 10939727912) (lf 891803990382477350) (lf 9731940491)) (node (lf 31339638579237) (lf 105557411561500) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 936825694683004940) (lf 117112149942421) (lf 117112149942421)) (node (lf 1958079) (lf 747672308155727880) (lf 1958079) (lf 1958079))) (node (node (lf 83417800140907063963435012) (lf 981891934036115520) (lf 1062952873400696880) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 1135007169977434152) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 909832139095752740) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227943) (lf 8707601870102859120652) (lf 3227943) (lf 3227943))) (node (node (lf 1564827) (lf 79168327188496) (lf 9002947957855609290808) (lf 1564827)) (node (lf 14295801989) (lf 105561169854516) (lf 14295801989) (lf 14295801989)) (node (lf 16846250187) (lf 860290894866645042) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 6789149498030877360148) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13221568645) (lf 10939170840) (lf 936838887815643172) (lf 13221568645)) (node (lf 15906349227) (lf 138546786926616) (lf 15906349227) (lf 15906349227)) (node (lf 123709085573265) (lf 1004392885984198664) (lf 123709085573265) (lf 123709085573265)) (node (lf 16846315739) (lf 1004423677142073424) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706439) (lf 95668451344430) (lf 7674692302657953431590) (lf 13892706439)) (node (lf 64325524299813) (lf 8053489692) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116164807) (lf 860280997248581652) (lf 135804116164807) (lf 135804116164807)) (node (lf 3187075) (lf 990866690986606600) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 1135020368882270286) (lf 1062970465587003440) (lf 14429642899)) (node (lf 1548349) (lf 963886874261880872) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 91265840840742) (lf 794719) (lf 794719)) (node (lf 3195187) (lf 7231925394598193938444) (lf 3195187) (lf 3195187))) (node (node (lf 4362346513) (lf 8043564121643404345360) (lf 9002920938456868274236) (lf 4362346513)) (node (lf 14027382921) (lf 8265069186607118663734) (lf 14027382921) (lf 14027382921)) (node (lf 16040943823) (lf 1004406083345154104) (lf 16040943823) (lf 16040943823)) (node (lf 3490145) (lf 6936777493816350752788) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208417415) (lf 138549404860440) (lf 7674674287159932289060) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 1008906378532012056) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 120410819158163) (lf 1004417075240370184) (lf 120410819158163) (lf 120410819158163)) (node (lf 139105067049149) (lf 1099008059235991647) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88520417976457) (lf 10939727924) (lf 7231925411090868355114) (lf 88520417976457)) (node (lf 135801968418983) (lf 963886874261880860) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967193) (lf 909832138022010900) (lf 8120967193) (lf 8120967193)) (node (lf 3293453) (lf 7453367386077380771848) (lf 3293453) (lf 3293453))) (node (node (lf 6107144219) (lf 119859854639194) (lf 9002893911361545863218) (lf 6107144219)) (node (lf 138551351550138) (lf 864786790262145070) (lf 138551351550138) (lf 138551351550138)) (node (lf 843877) (lf 105014769352746) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 8707709956493916209164) (lf 3350935) (lf 3350935))) (node (node (lf 10773132748219717271556) (lf 837748703581650960) (lf 8707854102468317904964) (lf 10773132748219717271556)) (node (lf 1053955576127045770) (lf 7896161332227578953792) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 945859282216828988) (lf 16846332147) (lf 16846332147)) (node (lf 3408249) (lf 7453331363877431509012) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 107212047581200) (lf 7748569341049868779540) (lf 1138821)) (node (lf 31338833174565) (lf 8265105194513416765456) (lf 31338833174565) (lf 31338833174565)) (node (lf 6241689613) (lf 1135020364117508174) (lf 6241689613) (lf 6241689613)) (node (lf 112434676557187077582389332) (lf 990899676537126980) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11476787339) (lf 13087211548) (lf 8707800041680603316260) (lf 11476787339)) (node (lf 63225878470707) (lf 1008922871206674456) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241820693) (lf 860285394758287372) (lf 6241820693) (lf 6241820693)) (node (lf 2105595) (lf 8707529810309797806088) (lf 2105595) (lf 2105595))) (node (node (lf 12013756563) (lf 963877535123947578) (lf 891813885987192880) (lf 12013756563)) (node (lf 31339638497305) (lf 102258474123304) (lf 31339638497305) (lf 31339638497305)) (node (lf 9224371956382669815962) (lf 122606552743972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3408159) (lf 7674512144379207122956) (lf 3408159) (lf 3408159))) (node (node (lf 221207) (lf 79167521783824) (lf 7674728341350577111096) (lf 221207)) (node (lf 1153027620231119008) (lf 1008901982096457774) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449927751) (lf 107758515421232) (lf 7449927751) (lf 7449927751)) (node (lf 3162443) (lf 6125057704176870785044) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 963877532305375248) (lf 8707610890496253411364) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 138546786828312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297806) (lf 122606687084582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8658034805) (lf 936859779543466058) (lf 8658034805) (lf 8658034805))) (node (node (lf 3154255887) (lf 95668450787374) (lf 1098969576328527910) (lf 3154255887)) (node (lf 33538661834773) (lf 123151745089564) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206549) (lf 990868890211549196) (lf 134705007206549) (lf 134705007206549)) (node (lf 8658067553) (lf 7231871349203642138632) (lf 8658067553) (lf 8658067553))) (node (node (lf 83418980840616371454885892) (lf 1135012670153392192) (lf 1062957271447273520) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665754) (lf 981886979388424232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369885) (lf 1004417077119418404) (lf 8389369885) (lf 8389369885)) (node (lf 3408169) (lf 8707610877302113878028) (lf 3408169) (lf 3408169))) (node (node (lf 1826967) (lf 927820693310341136) (lf 8707854095871248138296) (lf 1826967)) (node (lf 12027736550504854511682) (lf 963886874261880884) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 1004410480989077554) (lf 1941613) (lf 1941613)) (node (lf 3293529) (lf 7674611227969055965204) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11074183301) (lf 107215269134360) (lf 1098968476816900132) (lf 11074183301)) (node (lf 15906152589) (lf 963865983540641816) (lf 15906152589) (lf 15906152589)) (node (lf 1712273) (lf 1004400582565707784) (lf 1712273) (lf 1712273)) (node (lf 16846119099) (lf 1099000918584492112) (lf 16846119099) (lf 16846119099))) (node (node (lf 26939175854093) (lf 100066497314868) (lf 7674728331454972461094) (lf 26939175854093)) (node (lf 1499191) (lf 1008908577555300380) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 860285395295158292) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293443) (lf 7231925392399170682888) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301653) (lf 1008922877850550356) (lf 7674674294856513683506) (lf 31337759301653)) (node (lf 33539064504349) (lf 981902372551442472) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843423) (lf 1004403883113906214) (lf 1843423) (lf 1843423)) (node (lf 3326259) (lf 7231952416195958210572) (lf 3326259) (lf 3326259))) (node (node (lf 15100813457) (lf 864770297587728400) (lf 8707854098070271393852) (lf 15100813457)) (node (lf 1613961) (lf 8265006138411358617658) (lf 1613961) (lf 1613961)) (node (lf 1958097) (lf 1004411580903374904) (lf 1958097) (lf 1958097)) (node (lf 3309923) (lf 7748434233061047418900) (lf 3309923) (lf 3309923)))) (node (node (node (lf 22541666230281) (lf 10939170844) (lf 7231970443788607258660) (lf 22541666230281)) (node (lf 131403384971431) (lf 102262634922008) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929188018558074372242) (lf 1004423672310235144) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141304224522429) (lf 6124949611188743929864) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 936828446616682632) (lf 138551552344116) (lf 7453313361573549899818) (lf 936828446616682632)) (node (lf 9076653869361651826838) (lf 1008923970718318620) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1004417076045676564) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 8707754990291166740488) (lf 3490065) (lf 3490065))) (node (node (lf 12550627467) (lf 1135030262339436640) (lf 7674755359649806499890) (lf 12550627467)) (node (lf 516143) (lf 1135002771930906670) (lf 516143) (lf 516143)) (node (lf 876647) (lf 860288695306485802) (lf 876647) (lf 876647)) (node (lf 3473729) (lf 7674728317161321299980) (lf 3473729) (lf 3473729))) (node (node (lf 10773348927598900822020) (lf 7896071233846752313360) (lf 8117504252211544850506) (lf 10773348927598900822020)) (node (lf 6241787979) (lf 1008911877701107776) (lf 6241787979) (lf 6241787979)) (node (lf 16577880243) (lf 1098983325056270396) (lf 16577880243) (lf 16577880243)) (node (lf 3187075) (lf 8707709960891962720276) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 89619861766160) (lf 8117513229723985657876) (lf 1138823)) (node (lf 31338833174537) (lf 9298140877041540218896) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 9298122900026426048596) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554908754132) (lf 1062972120760156228) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 13624500363) (lf 10939170856) (lf 8707854084876131860516) (lf 13624500363)) (node (lf 133602945163411) (lf 1008923970718318616) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045637) (lf 860290892316508172) (lf 64327672045637) (lf 64327672045637)) (node (lf 2105535) (lf 6567779555349635563528) (lf 2105535) (lf 2105535))) (node (node (lf 15944596496403) (lf 107214866939962) (lf 990893079265738800) (lf 15944596496403)) (node (lf 66524816023593) (lf 117653515960360) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555816989) (lf 860290893927120932) (lf 53332555816989) (lf 53332555816989)) (node (lf 3178789) (lf 738667307924226060) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 837748699420655632) (lf 9002893914660080746552) (lf 86441664369572614215221262)) (node (lf 614467) (lf 954863182198259764) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 122609505796144) (lf 7315742795) (lf 7315742795)) (node (lf 3408207) (lf 6936714443421567451156) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2483134469) (lf 89619862323216) (lf 6936741473815424745508) (lf 2483134469)) (node (lf 15772016811) (lf 102258474024984) (lf 15772016811) (lf 15772016811)) (node (lf 6510223439) (lf 860264503768612872) (lf 6510223439) (lf 6510223439)) (node (lf 8389615731) (lf 1004423676739420234) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301985295) (lf 878307492130979886) (lf 6936804525309719674918) (lf 5301985295)) (node (lf 64324987412501) (lf 837765192095219740) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364884) (lf 1062972117002059788) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8657838145) (lf 765686706665242632) (lf 8657838145) (lf 8657838145))) (node (node (lf 14228299922) (lf 963883580894396494) (lf 936859778536783920) (lf 14228299922)) (node (lf 138001394393267) (lf 954868679756480552) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218709) (lf 1004423674189283364) (lf 139103322218709) (lf 139103322218709)) (node (lf 3195179) (lf 846753699786522636) (lf 3195179) (lf 3195179))) (node (node (lf 1318945) (lf 79172890591248) (lf 7748515319844572790844) (lf 1318945)) (node (lf 14430101703) (lf 117655797940276) (lf 14430101703) (lf 14430101703)) (node (lf 16980484331) (lf 1004418177570586674) (lf 16980484331) (lf 16980484331)) (node (lf 3473755) (lf 828743699055116308) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2617319431) (lf 116561319460888) (lf 7305712384087305895972) (lf 2617319431)) (node (lf 129753781928076) (lf 105557411659800) (lf 129753781928076) (lf 129753781928076)) (node (lf 102157552558725185994768402) (lf 882810539452432392) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329366077) (lf 1098993770618060882) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 44533509398541) (lf 105564055535668) (lf 8707773021182350671910) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 1008911876090232860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120885333) (lf 860290892853379092) (lf 8120885333) (lf 8120885333)) (node (lf 3211529) (lf 6936804508817045258248) (lf 3211529) (lf 3211529))) (node (node (lf 3825410069) (lf 1008923975214694486) (lf 8707709977384637136946) (lf 3825410069)) (node (lf 68723839311925) (lf 1008926169741606952) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843297) (lf 945860936248999974) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 7748461250260765179916) (lf 3424567) (lf 3424567))) (node (node (lf 319523) (lf 79172890689552) (lf 8707773037675025088580) (lf 319523)) (node (lf 6107553867) (lf 8265105217603160948794) (lf 6107553867) (lf 6107553867)) (node (lf 140753462198480) (lf 1062954527768805432) (lf 140753462198480) (lf 140753462198480)) (node (lf 3342701) (lf 7305739396888977145876) (lf 3342701) (lf 3342701)))) (node (node (node (lf 9740061028098481635332) (lf 102265520603164) (lf 7674728330355460833316) (lf 9740061028098481635332)) (node (lf 1071961176664260750) (lf 963875879145439256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6241820755) (lf 1098953083654496264) (lf 6241820755) (lf 6241820755)) (node (lf 139104127525053) (lf 7453115184498247565320) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1204243) (lf 878307492667850806) (lf 8707746001783609655338) (lf 1204243)) (node (lf 31339772813353) (lf 1135030259721961500) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357895706) (lf 990896931314827284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277077) (lf 8117504215927661133832) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 79167521751056) (lf 9002947954557074407474) (lf 15944730714125)) (node (lf 1564847) (lf 7896071250339426730030) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 882798991828877354) (lf 1990891) (lf 1990891)) (node (lf 3178821) (lf 9002893890470824935436) (lf 3178821) (lf 3178821))) (node (node (lf 30239724199943) (lf 9298023783451228373008) (lf 8117513262709334491216) (lf 30239724199943)) (node (lf 7315480645) (lf 8043735292514105196622) (lf 7315480645) (lf 7315480645)) (node (lf 9224480056519836713138) (lf 891820484734795844) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3416479) (lf 7748515297854340235284) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 8707754996888236507156) (lf 155653)) (node (lf 88859811120682653817520134) (lf 927820696129224720) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241787973) (lf 963883578008715342) (lf 6241787973) (lf 6241787973)) (node (lf 68727597867109) (lf 936856487451033668) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 2885787659) (lf 116561319460892) (lf 7674737337554715590692) (lf 2885787659)) (node (lf 35737416572945) (lf 954876376337989656) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327672045651) (lf 860277698176778252) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445872510601273245884) (lf 6124985639985762959368) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 5570453523) (lf 1135007172595253302) (lf 882803388063301680) (lf 5570453523)) (node (lf 66524816023607) (lf 927837185984806952) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733373595) (lf 1098959680724262932) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375389) (lf 9003074032256896827400) (lf 3375389) (lf 3375389))) (node (node (lf 85837127537679366701088780) (lf 864770297587499024) (lf 7231970454783723536440) (lf 85837127537679366701088780)) (node (lf 96718788228421268288176160) (lf 8043708253324154880046) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 133056612024482) (lf 105015306240048) (lf 133056612024482) (lf 133056612024482)) (node (lf 3342661) (lf 9002920912068589207564) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335435) (lf 864780748316999696) (lf 747687701318516772) (lf 1335435)) (node (lf 89462576903014139050622984) (lf 102258473926680) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 131405666967755) (lf 981902374564741206) (lf 131405666967755) (lf 131405666967755)) (node (lf 2023543) (lf 936857580520210502) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559941) (lf 117660831105064) (lf 828753594659766310) (lf 15944059559941)) (node (lf 1089973376418857106) (lf 138546787581976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206611) (lf 909832137485139980) (lf 134705007206611) (lf 134705007206611)) (node (lf 2023647) (lf 8117306057544056471560) (lf 2023647) (lf 2023647))) (node (node (lf 46732801155093) (lf 954870336271843392) (lf 909830483788398640) (lf 46732801155093)) (node (lf 1515702) (lf 864791188308672552) (lf 1515702) (lf 1515702)) (node (lf 53332555767837) (lf 891817740586237988) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326245) (lf 7453223273088327909388) (lf 3326245) (lf 3326245))) (node (node (lf 1826977) (lf 79172890492944) (lf 7748569360841078079544) (lf 1826977)) (node (lf 1728707) (lf 102262634922036) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 134148203995184) (lf 15906726059) (lf 15906726059)) (node (lf 3195219) (lf 8117306064141126238228) (lf 3195219) (lf 3195219)))) (node (node (node (lf 9463472261) (lf 1135014318145765392) (lf 882795691481890852) (lf 9463472261)) (node (lf 11476967565) (lf 119852807553048) (lf 11476967565) (lf 11476967565)) (node (lf 1712335) (lf 738665109907603464) (lf 1712335) (lf 1712335)) (node (lf 16980599019) (lf 1099000918181838922) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745222795) (lf 981880387217866798) (lf 9002839861568947552294) (lf 11745222795)) (node (lf 64325255864357) (lf 105557411659804) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839151175) (lf 1004392886789505044) (lf 5839151175) (lf 5839151175)) (node (lf 2105537) (lf 882780298319101960) (lf 2105537) (lf 2105537))) (node (node (lf 3691192343) (lf 113260637388878) (lf 1062963868517138480) (lf 3691192343)) (node (lf 9224227824150620029082) (lf 954876376337989672) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138553297944788) (lf 1098968476817285156) (lf 138553297944788) (lf 138553297944788)) (node (lf 3359023) (lf 1062926485121531916) (lf 3359023) (lf 3359023))) (node (node (lf 2214797329) (lf 7084333429808762830864) (lf 7748542341442337062972) (lf 2214797329)) (node (lf 1630405) (lf 1135030259721961524) (lf 1630405) (lf 1630405)) (node (lf 1958123) (lf 1098976173398679602) (lf 1958123) (lf 1958123)) (node (lf 3408225) (lf 1062930883168043028) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 123158389325848) (lf 7231952429390097743908) (lf 11208302727)) (node (lf 26941189349415) (lf 138546787024920) (lf 26941189349415) (lf 26941189349415)) (node (lf 133605092925651) (lf 909801897895477256) (lf 133605092925651) (lf 133605092925651)) (node (lf 114852675792886373586534460) (lf 1098999263142862940) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 82209907429036952849055752) (lf 117658683621428) (lf 936842186350526506) (lf 82209907429036952849055752)) (node (lf 101717107859607) (lf 981897974504865820) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967253) (lf 891817739512496148) (lf 8120967253) (lf 8120967253)) (node (lf 3178765) (lf 7231970428395444469768) (lf 3178765) (lf 3178765))) (node (node (lf 1946378259) (lf 1135024766928781398) (lf 7748515314347014651954) (lf 1946378259)) (node (lf 139101174472891) (lf 138546787581992) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564941984) (lf 1098983323579875366) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506491) (lf 7453331359479384997900) (lf 3506491) (lf 3506491))) (node (node (lf 1400995) (lf 7084387473004291375120) (lf 8117513256112264724548) (lf 1400995)) (node (lf 129207314768011) (lf 8043708263219759530048) (lf 129207314768011) (lf 129207314768011)) (node (lf 8255332435) (lf 882808887433527356) (lf 8255332435) (lf 8255332435)) (node (lf 3309941) (lf 8707691946493453205524) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 155659) (lf 102265520676922) (lf 8117477200926966628372) (lf 155659)) (node (lf 95668720124038) (lf 954842293893496848) (lf 95668720124038) (lf 95668720124038)) (node (lf 6241787917) (lf 9298140911126400680014) (lf 6241787917) (lf 6241787917)) (node (lf 68727329300565) (lf 945863680263340100) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10403029131) (lf 123151745048604) (lf 8707773020082839044132) (lf 10403029131)) (node (lf 1466419) (lf 113257751363608) (lf 1466419) (lf 1466419)) (node (lf 64327135158293) (lf 860280996711710732) (lf 64327135158293) (lf 64327135158293)) (node (lf 1007727) (lf 6936642379230459625480) (lf 1007727) (lf 1007727))) (node (node (lf 14161191059) (lf 927843788759089210) (lf 1098976173398310960) (lf 14161191059)) (node (lf 35737953542185) (lf 95665565057064) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191345281055680184474) (lf 1004393987374891044) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490077) (lf 6936642381429482881036) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736230924) (lf 1008885487810838544) (lf 9002857885863061717048) (lf 85837127663781805736230924)) (node (lf 1153027620231151800) (lf 8265105211006091182126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 105015977410608) (lf 7852564549) (lf 7852564549)) (node (lf 3260743) (lf 9002947933666353479692) (lf 3260743) (lf 3260743)))) (node (node (node (lf 7158066364012550996100) (lf 954852740864573456) (lf 7231871364596804927524) (lf 7158066364012550996100)) (node (lf 32438747488267) (lf 117653515763736) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717199) (lf 1135024762164019286) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880247) (lf 1062958370959122502) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731940485) (lf 13087211560) (lf 936839987327270950) (lf 9731940485)) (node (lf 31339638579221) (lf 116553870016540) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470319253) (lf 1004417075508805644) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445859000902036996286) (lf 6567788562548890320904) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 83418980732527781374738436) (lf 1008911880586788928) (lf 909834881834975280) (lf 83418980732527781374738436)) (node (lf 33539064487979) (lf 864793387331960872) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369941) (lf 1004413778584485924) (lf 8389369941) (lf 8389369941)) (node (lf 3309863) (lf 6789149493632830849036) (lf 3309863) (lf 3309863))) (node (node (lf 1826971) (lf 819734300642836496) (lf 8117513249515194957880) (lf 1826971)) (node (lf 116561454579844) (lf 1135012667535654964) (lf 116561454579844) (lf 116561454579844)) (node (lf 16846250155) (lf 1004406082942500914) (lf 16846250155) (lf 16846250155)) (node (lf 3178841) (lf 7231871355800711905300) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000375941) (lf 13086654488) (lf 945846087204601892) (lf 10000375941)) (node (lf 15906201741) (lf 95661001654296) (lf 15906201741) (lf 15906201741)) (node (lf 14027448465) (lf 1004393985495842824) (lf 14027448465) (lf 14027448465)) (node (lf 16846315707) (lf 1062963868517261392) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892968591) (lf 107214061633582) (lf 8117414160427787976742) (lf 13892968591)) (node (lf 64325524299797) (lf 138546787024924) (lf 64325524299797) (lf 64325524299797)) (node (lf 118211661586583) (lf 1004396185324437524) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 1062924286098276360) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 963886881576763476) (lf 1098999263142838320) (lf 12282159239)) (node (lf 35738222026805) (lf 1008922871206674472) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 122606686961702) (lf 778331) (lf 778331)) (node (lf 3227955) (lf 7674647252368028483596) (lf 3227955) (lf 3227955))) (node (node (lf 6509830161) (lf 8264925050528321617936) (lf 8117504244514963456060) (lf 6509830161)) (node (lf 1630345) (lf 927841586850152502) (lf 1630345) (lf 1630345)) (node (lf 16040943791) (lf 882810542673657912) (lf 16040943791) (lf 16040943791)) (node (lf 3514795) (lf 7231925398996240449556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 138551552344088) (lf 8117396144929766834212) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 100063611633688) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 133605361377491) (lf 945830694914506760) (lf 133605361377491) (lf 133605361377491)) (node (lf 141304224719085) (lf 1099008066416705644) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 114908697043081) (lf 8053612596) (lf 8707664936990316838954) (lf 114908697043081)) (node (lf 7010591510958326464662) (lf 1008922871206674460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956272724) (lf 909808494965243924) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 3375377) (lf 7674728314962298044424) (lf 3375377) (lf 3375377))) (node (node (lf 6107389979) (lf 1135026965952036954) (lf 7674737345251296985138) (lf 6107389979)) (node (lf 532543) (lf 954858784151732270) (lf 532543) (lf 532543)) (node (lf 876645) (lf 122606955397162) (lf 876645) (lf 876645)) (node (lf 3375425) (lf 9002857861673805905932) (lf 3375425) (lf 3375425))) (node (node (lf 10773348927599102173218) (lf 9297996761853464100880) (lf 9003002007648207601732) (lf 10773348927599102173218)) (node (lf 1053962173196812426) (lf 8043744292016778559552) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 1004418178241675324) (lf 16443662547) (lf 16443662547)) (node (lf 3424633) (lf 7674692292762348781588) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 89619861569552) (lf 8117504222524730900500) (lf 1204357)) (node (lf 22542605918217) (lf 963849493148254224) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315431437) (lf 8043744303011894837332) (lf 7315431437) (lf 7315431437)) (node (lf 112434528969722038816768052) (lf 1004423676336767044) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624270987) (lf 138549404860444) (lf 9002947946860493013028) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 116556286296088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433477) (lf 1004400582834143244) (lf 7852433477) (lf 7852433477)) (node (lf 2105591) (lf 9002677715489687502856) (lf 2105591) (lf 2105591))) (node (node (lf 14161240211) (lf 981891933633462330) (lf 909828284765110320) (lf 14161240211)) (node (lf 66524279119913) (lf 105557411659816) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810525) (lf 1004400584444756004) (lf 1810525) (lf 1810525)) (node (lf 3440927) (lf 8707529812508821061644) (lf 3440927) (lf 3440927))) (node (node (lf 221199) (lf 783705503086903312) (lf 7748515317645549535288) (lf 221199)) (node (lf 1597507) (lf 9298167915131978907694) (lf 1597507) (lf 1597507)) (node (lf 7986798663) (lf 111063492804656) (lf 7986798663) (lf 7986798663)) (node (lf 3244363) (lf 738671705970737172) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 981874338628845584) (lf 9002758795676143108132) (lf 2483101701)) (node (lf 10994736881380117200906) (lf 95660598951960) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092566125265038) (lf 122607492390962) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121131065) (lf 1004417079669555274) (lf 8121131065) (lf 8121131065))) (node (node (lf 5301739535) (lf 819750800632234030) (lf 6789203551122010554406) (lf 5301739535)) (node (lf 64325524299827) (lf 8053391388) (lf 64325524299827) (lf 64325524299827)) (node (lf 134704470204565) (lf 1004423672578670604) (lf 134704470204565) (lf 134704470204565)) (node (lf 8658067521) (lf 7674593206973476683784) (lf 8658067521) (lf 8658067521))) (node (node (lf 83418980840616371656237060) (lf 1135014321366990912) (lf 1098986069003108400) (lf 83418980840616371656237060)) (node (lf 94905178124558541550600218) (lf 1008908577555300392) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890978005) (lf 945860936114782244) (lf 123709890978005) (lf 123709890978005)) (node (lf 3424553) (lf 7674611223571009454092) (lf 3424553) (lf 3424553))) (node (node (lf 1564815) (lf 954842291477217296) (lf 7305793462074738245692) (lf 1564815)) (node (lf 12027664488512300269574) (lf 1008922871206674484) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399517284) (lf 1004411580500721714) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359067) (lf 8707628896098669903892) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 113260637044760) (lf 6789203550022498926628) (lf 13221666949)) (node (lf 15906349197) (lf 1008901980485435416) (lf 15906349197) (lf 15906349197)) (node (lf 15101206673) (lf 860288693024784392) (lf 15101206673) (lf 15101206673)) (node (lf 9298289549712696230074) (lf 990907373118521426) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 26939175854089) (lf 107214597963828) (lf 8707745999584586399782) (lf 26939175854089)) (node (lf 31339772796967) (lf 102262634922012) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 1004400583371014164) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326211) (lf 7674647250169005228040) (lf 3326211) (lf 3326211))) (node (node (lf 1677910037) (lf 116561319755860) (lf 8707691962986127622194) (lf 1677910037)) (node (lf 68723570860085) (lf 1008923970718318632) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 882796792805621798) (lf 1827035) (lf 1827035)) (node (lf 3424565) (lf 7305739392490930634764) (lf 3424565) (lf 3424565))) (node (node (lf 15101075617) (lf 954842291477315600) (lf 9003074060844199149628) (lf 15101075617)) (node (lf 1712265) (lf 864793391090106426) (lf 1712265) (lf 1712265)) (node (lf 2105581) (lf 1004413779926663224) (lf 2105581) (lf 2105581)) (node (lf 3342691) (lf 9002812830075578630164) (lf 3342691) (lf 3342691)))) (node (node (node (lf 79790579942186610048679940) (lf 13086654492) (lf 7674692301558441803812) (lf 79790579942186610048679940)) (node (lf 131403384938639) (lf 1135009369000722456) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929206032956583854226) (lf 1062954524547579912) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664527069) (lf 6789032397843495747592) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 936836693155233932) (lf 837769597188259894) (lf 7674674290458467172394) (lf 936836693155233932)) (node (lf 9076653868811560468630) (lf 117655797940252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 945860935041040404) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178773) (lf 7674755336560062316552) (lf 3178773) (lf 3178773))) (node (node (lf 14698111115) (lf 1135030264486920288) (lf 7748569357542543196210) (lf 14698111115)) (node (lf 1581247) (lf 7084369475098456277038) (lf 1581247) (lf 1581247)) (node (lf 942183) (lf 1004403883382341674) (lf 942183) (lf 942183)) (node (lf 3506497) (lf 7748515293456293724172) (lf 3506497) (lf 3506497))) (node (node (lf 11074289796) (lf 8043645186436697161744) (lf 8707800062571324244042) (lf 11074289796)) (node (lf 7315529803) (lf 9298167925027583557696) (lf 7315529803) (lf 7315529803)) (node (lf 16846315731) (lf 1098981670956818492) (lf 16846315731) (lf 16846315731)) (node (lf 3219847) (lf 9002857866071852417044) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 107212047810576) (lf 9002956945263654748180) (lf 1204359)) (node (lf 31339370061861) (lf 1008885489422041104) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929465414) (lf 8265123246295321624660) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16913441010) (lf 1098986074036666436) (lf 16913441010) (lf 16913441010))) (node (node (lf 1155085) (lf 100066497314856) (lf 9003001990056021557284) (lf 1155085)) (node (lf 133603213598867) (lf 117655797940248) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995510293) (lf 882810539720867852) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056439) (lf 6789140484234552836104) (lf 2056439) (lf 2056439))) (node (node (lf 29139004465171) (lf 1135009371618508858) (lf 1062950674377408560) (lf 29139004465171)) (node (lf 66524816023577) (lf 119852807651368) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369947) (lf 1004406082002976804) (lf 8389369947) (lf 8389369947)) (node (lf 3195173) (lf 6789140486433576091660) (lf 3195173) (lf 3195173))) (node (node (lf 1319067) (lf 864770297587531792) (lf 7674737348549831868472) (lf 1319067)) (node (lf 680003) (lf 100063611633716) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 122609640030256) (lf 7315742763) (lf 7315742763)) (node (lf 3457359) (lf 7231862348601457147924) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630618117) (lf 107212048367632) (lf 7674611236765148987428) (lf 4630618117)) (node (lf 15772115115) (lf 105557411561496) (lf 15772115115) (lf 15772115115)) (node (lf 5436465169) (lf 630578720997998600) (lf 5436465169) (lf 5436465169)) (node (lf 8389615707) (lf 1062960575552520266) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 927837191689322542) (lf 7231952430489609371686) (lf 9731956875)) (node (lf 33538930286629) (lf 954858784151683100) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098995421161226388) (lf 1098983321835044876) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105597) (lf 8707628889501600137224) (lf 2105597) (lf 2105597))) (node (node (lf 116558232961156) (lf 963883583041880142) (lf 990902974870536240) (lf 116558232961156)) (node (lf 138001394393259) (lf 963875879145439272) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520916) (lf 1062954526426628132) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3244331) (lf 882782497342357516) (lf 3244331) (lf 3244331))) (node (node (lf 2214830105) (lf 1134986279256391696) (lf 8117450201319434911804) (lf 2214830105)) (node (lf 13893165191) (lf 1135024762163740724) (lf 13893165191) (lf 13893165191)) (node (lf 2072813) (lf 990896933328093234) (lf 2072813) (lf 2072813)) (node (lf 3490139) (lf 846758097833033748) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764803079) (lf 117658683621400) (lf 7674647265562168016932) (lf 4764803079)) (node (lf 129754989936780) (lf 116553870114840) (lf 129754989936780) (lf 129754989936780)) (node (lf 102158438002440724053245970) (lf 882780300131205128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329235005) (lf 1098993765584724050) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 44533509398537) (lf 107215269134388) (lf 8117504232420335550502) (lf 44533509398537)) (node (lf 93696104730988573316399126) (lf 105561169854492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839167513) (lf 1004406080929234964) (lf 5839167513) (lf 5839167513)) (node (lf 3227913) (lf 7231952413996934955016) (lf 3227913) (lf 3227913))) (node (node (lf 2214797321) (lf 1008923977362178134) (lf 9002857882564526833714) (lf 2214797321)) (node (lf 68723839311901) (lf 119854821228584) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095471648) (lf 1004418176765280294) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3506487) (lf 8117396131735627300876) (lf 3506487) (lf 3506487))) (node (node (lf 352291) (lf 1134986279256490000) (lf 9002920942854914785348) (lf 352291)) (node (lf 50033081278475) (lf 9298167921729048674362) (lf 50033081278475) (lf 50033081278475)) (node (lf 1990771) (lf 1062950674377728056) (lf 1990771) (lf 1990771)) (node (lf 3285391) (lf 7453313349478921994260) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9731907719) (lf 107214866432028) (lf 7748515306650433257508) (lf 9731907719)) (node (lf 1071961176664227982) (lf 981890277923356696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933445) (lf 1099000913752653832) (lf 5704933445) (lf 5704933445)) (node (lf 9445872513900345131228) (lf 7674476113383164837896) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3422724115) (lf 954870335600754742) (lf 8117504234619358806058) (lf 3422724115)) (node (lf 31339772813337) (lf 138546787581980) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439179) (lf 990873288258060308) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293461) (lf 8707800026287440527368) (lf 3293461) (lf 3293461))) (node (node (lf 33537050976269) (lf 783705503086870544) (lf 8707809056576439468082) (lf 33537050976269)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 909832139498405930) (lf 1925315) (lf 1925315)) (node (lf 3195205) (lf 7674737324360576057356) (lf 3195205) (lf 3195205))) (node (node (lf 56628540203047) (lf 7822347307946563190800) (lf 8707854109065387671632) (lf 56628540203047)) (node (lf 5033730061) (lf 8265096221399022469198) (lf 5033730061) (lf 5033730061)) (node (lf 2007157) (lf 1004411581708681284) (lf 2007157) (lf 2007157)) (node (lf 3441021) (lf 8117450179329202356244) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 9002902902068126203924) (lf 286725)) (node (lf 100617059360903) (lf 9298086833846011674640) (lf 100617059360903) (lf 100617059360903)) (node (lf 7315529797) (lf 9298122896727891165262) (lf 7315529797) (lf 7315529797)) (node (lf 68727597867093) (lf 936856481008582724) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5033271307) (lf 117660831105052) (lf 9002902910864219226148) (lf 5033271307)) (node (lf 11215908654132681310224) (lf 963883575726948376) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995624981) (lf 738667311078342668) (lf 51132995624981) (lf 51132995624981)) (node (lf 1056891) (lf 666607514862911496) (lf 1056891) (lf 1056891))) (node (node (lf 10134659219) (lf 1135014320695902262) (lf 936846584397054000) (lf 10134659219)) (node (lf 31339772715033) (lf 954858784151683112) (lf 31339772715033) (lf 31339772715033)) (node (lf 138003407855819) (lf 1099000914557960212) (lf 138003407855819) (lf 138003407855819)) (node (lf 3391773) (lf 6124985642184786214924) (lf 3391773) (lf 3391773))) (node (node (lf 85837127663781805736280084) (lf 927820693310210064) (lf 7305757431078695960632) (lf 85837127663781805736280084)) (node (lf 96718788228421268019740704) (lf 7896161322331974303790) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852630117) (lf 122607492284464) (lf 7852630117) (lf 7852630117)) (node (lf 3162439) (lf 7748569336651822268428) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597579) (lf 878307490117713936) (lf 6567788577942053109796) (lf 1597579)) (node (lf 10920724715757726105608) (lf 105557411463192) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 114912858300559) (lf 9298140915524447191126) (lf 114912858300559) (lf 114912858300559)) (node (lf 8121147479) (lf 945864779774967878) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946296333) (lf 119857706909736) (lf 846767993437683750) (lf 1946296333)) (node (lf 8929061901273685835922) (lf 95660598951964) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330785941) (lf 909804096918732812) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023615) (lf 8707601867903835865096) (lf 2023615) (lf 2023615))) (node (node (lf 29139004465157) (lf 963877535526600768) (lf 936852081955274800) (lf 29139004465157)) (node (lf 12886417590) (lf 1008906378532012072) (lf 12886417590) (lf 12886417590)) (node (lf 8389402717) (lf 891802892548751396) (lf 8389402717) (lf 8389402717)) (node (lf 3162407) (lf 7674584201973245181964) (lf 3162407) (lf 3162407))) (node (node (lf 1269911) (lf 1134986279256293392) (lf 8117504242315940200504) (lf 1269911)) (node (lf 1613893) (lf 1135009369000722484) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 860288695843356722) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 9002749779680795328532) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10000343173) (lf 13086457880) (lf 891802890870849572) (lf 10000343173)) (node (lf 15906201765) (lf 123151745089560) (lf 15906201765) (lf 15906201765)) (node (lf 14027448465) (lf 860277697908342792) (lf 14027448465) (lf 14027448465)) (node (lf 16980599003) (lf 945870277333106768) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892706443) (lf 1008901984982138926) (lf 7305757421183091310630) (lf 13892706443)) (node (lf 64325255864341) (lf 116553870114844) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839151127) (lf 860278798225293332) (lf 5839151127) (lf 5839151127)) (node (lf 17248821441) (lf 909801896485978120) (lf 17248821441) (lf 17248821441))) (node (node (lf 5838675991) (lf 113262784872526) (lf 1098992666072973360) (lf 5838675991)) (node (lf 9224227824150619963546) (lf 1008919572671741992) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138553499295956) (lf 1099000915631702052) (lf 138553499295956) (lf 138553499295956)) (node (lf 3244337) (lf 1098955282677366796) (lf 3244337) (lf 3244337))) (node (node (lf 4362346521) (lf 7822203192758487072784) (lf 8117477222917199183932) (lf 4362346521)) (node (lf 13356277897) (lf 138546787582004) (lf 13356277897) (lf 13356277897)) (node (lf 1958095) (lf 1099000916571226162) (lf 1958095) (lf 1958095)) (node (lf 3440993) (lf 1098959680723877908) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208351879) (lf 10939727896) (lf 7305739405685070168100) (lf 11208351879)) (node (lf 61026184060971) (lf 864791188308672536) (lf 61026184060971) (lf 61026184060971)) (node (lf 118211795902611) (lf 1004413776705437704) (lf 118211795902611) (lf 118211795902611)) (node (lf 139105067245789) (lf 1099000919389798492) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 79724190736521) (lf 117660831105076) (lf 1062942977795948586) (lf 79724190736521)) (node (lf 135802102669479) (lf 1008919572671741980) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510256153) (lf 891794096455729172) (lf 6510256153) (lf 6510256153)) (node (lf 3244301) (lf 7674692286165279014920) (lf 3244301) (lf 3244301))) (node (node (lf 1946378251) (lf 1008926174237950042) (lf 8117450195821876772914) (lf 1946378251)) (node (lf 16980091067) (lf 819750793317351470) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005126304) (lf 1098969576328912934) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522875) (lf 7674692288364302270476) (lf 3522875) (lf 3522875))) (node (node (lf 1466531) (lf 7896044212248988041232) (lf 8707809066472044118084) (lf 1466531)) (node (lf 1053962173398212802) (lf 8265069192104676802624) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 1004411581171810364) (lf 7718199347) (lf 7718199347)) (node (lf 3252619) (lf 9002839851673342902292) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564055560256) (lf 8707773011286746021908) (lf 77978150488493595035746308)) (node (lf 100066766635142) (lf 9298113855443775946768) (lf 100066766635142) (lf 100066766635142)) (node (lf 7315529741) (lf 1008919574282502222) (lf 7315529741) (lf 7315529741)) (node (lf 68727329300533) (lf 1004418178778546244) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11476770955) (lf 123156241842204) (lf 7748569349845961801764) (lf 11476770955)) (node (lf 32439284441139) (lf 1135020364117164056) (lf 32439284441139) (lf 32439284441139)) (node (lf 6241820741) (lf 105012756086796) (lf 6241820741) (lf 6241820741)) (node (lf 1007711) (lf 7231790284410349322248) (lf 1007711) (lf 1007711))) (node (node (lf 12013723795) (lf 927848738104918074) (lf 846777889042399280) (lf 12013723795)) (node (lf 35737953542169) (lf 1135002771930857512) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956933029675162) (lf 860280998322323492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522845) (lf 7231790286609372577804) (lf 3522845) (lf 3522845))) (node (node (lf 270363) (lf 79172890460176) (lf 7305793459875714990136) (lf 270363)) (node (lf 9445602264933595545760) (lf 963865985822670894) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564517) (lf 122608163455024) (lf 7852564517) (lf 7852564517)) (node (lf 3293511) (lf 8707854071681992327180) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1089541) (lf 954870333050617872) (lf 7674593222366639472676) (lf 1089541)) (node (lf 58827831894059) (lf 123151744991256) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125297862) (lf 1008926171352268890) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577650871) (lf 1098987168514957382) (lf 16577650871) (lf 16577650871))) (node (node (lf 79174300680324) (lf 138549404860456) (lf 990883183661023270) (lf 79174300680324)) (node (lf 64325255864371) (lf 117653515862044) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 945860934504169484) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105473) (lf 6789149491433807593480) (lf 2105473) (lf 2105473))) (node (node (lf 83418980840616371656237074) (lf 1008913531800387648) (lf 936856480001851440) (lf 83418980840616371656237074)) (node (lf 32439015923739) (lf 954865381221548072) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241820701) (lf 936853736860024868) (lf 6241820701) (lf 6241820701)) (node (lf 3326247) (lf 7231871351402665394188) (lf 3326247) (lf 3326247))) (node (node (lf 1237135) (lf 837748699420753936) (lf 8707809059874974351416) (lf 1237135)) (node (lf 1630279) (lf 1008919572671742004) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 882810542271004722) (lf 15772246187) (lf 15772246187)) (node (lf 3211609) (lf 8707610881700160389140) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11074117765) (lf 107214597963800) (lf 990882084149395492) (lf 11074117765)) (node (lf 12684927117) (lf 864786790262095896) (lf 12684927117) (lf 12684927117)) (node (lf 1843409) (lf 105012487651336) (lf 1843409) (lf 1843409)) (node (lf 16846250203) (lf 1062972121565462608) (lf 16846250203) (lf 16846250203))) (node (node (lf 7600842263877932630150) (lf 1135002774548742190) (lf 8707709970787567370278) (lf 7600842263877932630150)) (node (lf 64324987297813) (lf 864791188308672540) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 105013292957716) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260675) (lf 1098953083654111240) (lf 3260675) (lf 3260675))) (node (node (lf 14429642887) (lf 981901280086278228) (lf 1099008059235991600) (lf 14429642887)) (node (lf 35738222026781) (lf 116556286296104) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 860285396503117862) (lf 778327) (lf 778327)) (node (lf 3277107) (lf 8707664920497642422284) (lf 3277107) (lf 3277107))) (node (node (lf 6510092321) (lf 783705508053106704) (lf 8707800054874742849596) (lf 6510092321)) (node (lf 1712325) (lf 8265105215404137693238) (lf 1712325) (lf 1712325)) (node (lf 16040714415) (lf 882806688410271800) (lf 16040714415) (lf 16040714415)) (node (lf 3539297) (lf 7305712375291212873748) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 10939072540) (lf 8707691955289546227748) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 864793387331960856) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056162730178) (lf 1004418174752014344) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 141304224719069) (lf 5460866824533992112136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 114909770817677) (lf 13087211572) (lf 6936804527508742930474) (lf 114909770817677)) (node (lf 9076653869361651925158) (lf 1135023662652096540) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054145634328) (lf 1004413777510744084) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3408145) (lf 8707745983091911983112) (lf 3408145) (lf 3408145))) (node (node (lf 12550627475) (lf 123156242038880) (lf 8707755013380910923826) (lf 12550627475)) (node (lf 516155) (lf 963865983540690990) (lf 516155) (lf 516155)) (node (lf 942181) (lf 860285396771553322) (lf 942181) (lf 942181)) (node (lf 3408193) (lf 7305793435686459179020) (lf 3408193) (lf 3408193))) (node (node (lf 10773348921001831055364) (lf 7600923328666862616592) (lf 9003074065242245660740) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 8265105220901695832128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 990895278490615868) (lf 16443662515) (lf 16443662515)) (node (lf 3449251) (lf 7748479269057321205780) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 107212047613968) (lf 8707800032884510294036) (lf 1335429)) (node (lf 31339370061863) (lf 9298122862643030704144) (lf 31339370061863) (lf 31339370061863)) (node (lf 7315628045) (lf 8265105231896812109908) (lf 7315628045) (lf 7315628045)) (node (lf 112434676543674628493180980) (lf 1062957277017636932) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11476885643) (lf 138551552344092) (lf 8117513238520078680100) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 1135023662652096536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5704818709) (lf 860288693293219852) (lf 5704818709) (lf 5704818709)) (node (lf 2105583) (lf 6125057697579801018376) (lf 2105583) (lf 2105583))) (node (node (lf 14161436819) (lf 1008908582051905594) (lf 936849882931986480) (lf 14161436819)) (node (lf 66524279119897) (lf 113254932578344) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321755) (lf 860288694903832612) (lf 6510321755) (lf 6510321755)) (node (lf 3490079) (lf 9002677717688710758412) (lf 3490079) (lf 3490079))) (node (node (lf 778267) (lf 79168327090192) (lf 8117450199120411656248) (lf 778267)) (node (lf 565315) (lf 837769590141796404) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 122609103093808) (lf 6912794663) (lf 6912794663)) (node (lf 3342667) (lf 6567779561946705330196) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 1008895936393117712) (lf 765702099828031524) (lf 4630585349)) (node (lf 12550791339) (lf 3489988632) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 105015977697340) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515448) (lf 945866978798223434) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5301723147) (lf 837765199141748782) (lf 7231925408891845099558) (lf 5301723147)) (node (lf 29140480991253) (lf 138546786926620) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653364932) (lf 1062954524816015372) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8658034785) (lf 8117315064743311228936) (lf 8658034785) (lf 8658034785))) (node (node (lf 10000416900) (lf 954876381639639118) (lf 936857579513495600) (lf 10000416900)) (node (lf 103916399648939) (lf 1135009369000722472) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103322218715) (lf 945846088077295652) (lf 139103322218715) (lf 139103322218715)) (node (lf 3506473) (lf 801717702841729036) (lf 3506473) (lf 3506473))) (node (node (lf 1826959) (lf 963849490866176016) (lf 7453367414664683094076) (lf 1826959)) (node (lf 12027736546106338197510) (lf 116556286296116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484331) (lf 909832140035276850) (lf 16980484331) (lf 16980484331)) (node (lf 3391835) (lf 9002776801278559600660) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 113262784528408) (lf 6936777502612443775012) (lf 13221798021)) (node (lf 103365502861452) (lf 95665565057048) (lf 103365502861452) (lf 103365502861452)) (node (lf 1728595) (lf 1004403881100640264) (lf 1728595) (lf 1728595)) (node (lf 2072701) (lf 1004423677276291154) (lf 2072701) (lf 2072701))) (node (node (lf 26939175837705) (lf 102265520603188) (lf 8707755006783841157158) (lf 26939175837705)) (node (lf 93696104730989123407855654) (lf 1135009369000722460) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 860288693830090772) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3350935) (lf 8707664918298619166728) (lf 3350935) (lf 3350935))) (node (node (lf 31337759285257) (lf 1135023667417153620) (lf 9002839868166017318962) (lf 31337759285257)) (node (lf 68723570860061) (lf 117655797940264) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 1004410480183771174) (lf 1827031) (lf 1827031)) (node (lf 3359031) (lf 7453313345080875483148) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 963849490866274320) (lf 7674755369545411149892) (lf 1335331)) (node (lf 114362498449544) (lf 9298023806540972556346) (lf 114362498449544) (lf 114362498449544)) (node (lf 1941713) (lf 1004417078461595704) (lf 1941713) (lf 1941713)) (node (lf 3178861) (lf 6936804515414115024916) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9739988966106397196292) (lf 100066497314844) (lf 9002857874867945439268) (lf 9739988966106397196292)) (node (lf 855780147877691534) (lf 927847081589604376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 1062924286098661384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664527037) (lf 6936606350433440595976) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 936836693155233928) (lf 878304194132918326) (lf 9002839863767970807850) (lf 936836693155233928)) (node (lf 1515577) (lf 1008926169741606940) (lf 1515577) (lf 1515577)) (node (lf 104575551798932480008470554) (lf 945837291984273428) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3195157) (lf 8707773004689676255240) (lf 3195157) (lf 3195157))) (node (node (lf 14698373275) (lf 138551552344184) (lf 8117504239017405317170) (lf 14698373275)) (node (lf 1564859) (lf 8264979110216524578862) (lf 1564859) (lf 1564859)) (node (lf 942115) (lf 860290894329774122) (lf 942115) (lf 942115)) (node (lf 3522881) (lf 8117450174931155845132) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 8265006115321614434320) (lf 8707854105766852788298) (lf 1368103)) (node (lf 5436432397) (lf 1135012667536113728) (lf 5436432397) (lf 5436432397)) (node (lf 16846315699) (lf 1099000917242314812) (lf 16846315699) (lf 16846315699)) (node (lf 3375485) (lf 7453367392674450538516) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335431) (lf 819744752043212816) (lf 8707854076080038838292) (lf 1335431)) (node (lf 26940786647049) (lf 9298167898639304491024) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465358) (lf 1008922872817385556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443654356) (lf 1098986069003329604) (lf 16443654356) (lf 16443654356))) (node (node (lf 15944059559947) (lf 102265520603176) (lf 765703199339659302) (lf 15944059559947)) (node (lf 837769598262853778) (lf 1135024762163740696) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045589) (lf 882782499154460684) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056431) (lf 7231862342004387381256) (lf 2056431) (lf 2056431))) (node (node (lf 15944596496389) (lf 1135014320964337722) (lf 1098979471933243440) (lf 15944596496389)) (node (lf 66524279021593) (lf 123151745187880) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241869853) (lf 882810541331480612) (lf 6241869853) (lf 6241869853)) (node (lf 3227941) (lf 6936714439023520940044) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 954842291477118992) (lf 8707755016679445807160) (lf 1319063)) (node (lf 1614019) (lf 864793387331960884) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 122610311200816) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 7305649324896429572116) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483200005) (lf 1134986279256350736) (lf 801730896981262372) (lf 2483200005)) (node (lf 15771984011) (lf 113254932480024) (lf 15771984011) (lf 15771984011)) (node (lf 53331750412305) (lf 860268901815189512) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389615675) (lf 1062960569982378058) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 954858789453594670) (lf 7453313359374526644262) (lf 9731956871)) (node (lf 33538930286613) (lf 1008901980485435420) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002017000365523092) (lf 1098955282677751820) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17249050849) (lf 801715503818473480) (lf 17249050849) (lf 17249050849))) (node (node (lf 116558232961156) (lf 981897979403911246) (lf 1062960569982206000) (lf 116558232961156)) (node (lf 138001260109995) (lf 1008911876090232872) (lf 138001260109995) (lf 138001260109995)) (node (lf 123160135155924) (lf 1062939679261450276) (lf 123160135155924) (lf 123160135155924)) (node (lf 3260715) (lf 909804095509233676) (lf 3260715) (lf 3260715))) (node (node (lf 2214830097) (lf 783705503489703952) (lf 8707746011679214305340) (lf 2214830097)) (node (lf 14430036103) (lf 1008926169741606964) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 990889780932476978) (lf 1957999) (lf 1957999)) (node (lf 3539291) (lf 882786895388868628) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4765048839) (lf 117660831105048) (lf 8117369123332002562084) (lf 4765048839)) (node (lf 1062952877562298508) (lf 117653515960344) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 102158438020455122562727954) (lf 1004410478170505224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68726792364093) (lf 1099000918718709842) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 82208726765350394861289480) (lf 113260637044788) (lf 8707800042780114944038) (lf 82208726765350394861289480)) (node (lf 101717107957927) (lf 1135012667535654940) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120967255) (lf 882810540257738772) (lf 8120967255) (lf 8120967255)) (node (lf 3260681) (lf 7453313342881852227592) (lf 3260681) (lf 3260681))) (node (node (lf 3825410057) (lf 117658683899990) (lf 7305793456577180106802) (lf 3825410057)) (node (lf 68723570810909) (lf 1135026961187029032) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890896033) (lf 1004423674323501094) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522871) (lf 8707691942095406694412) (lf 3522871) (lf 3522871))) (node (node (lf 417827) (lf 7084369458605781860368) (lf 8117504248913009967172) (lf 417827)) (node (lf 99740291233317385788735498) (lf 1135009369001230394) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986913395) (lf 1062972119954849848) (lf 7986913395) (lf 7986913395)) (node (lf 3482023) (lf 7674674278363839266836) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9731907717) (lf 105564055535644) (lf 8117450188125295378468) (lf 9731907717)) (node (lf 35737416622121) (lf 1008911876090232856) (lf 35737416622121) (lf 35737416622121)) (node (lf 7852433491) (lf 860268902083624972) (lf 7852433491) (lf 7852433491)) (node (lf 9445872513900345131196) (lf 8117197971152999383048) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5570207763) (lf 981884785264377910) (lf 9003074050948594499626) (lf 5570207763)) (node (lf 66524279136309) (lf 95661001654312) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139091) (lf 1062954525352886292) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326229) (lf 9002947931467330224136) (lf 3326229) (lf 3326229))) (node (node (lf 51129237020685) (lf 79168327057424) (lf 9002956961756329164850) (lf 51129237020685)) (node (lf 35738222010417) (lf 864786794020339758) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925283) (lf 945849386612178986) (lf 1925283) (lf 1925283)) (node (lf 3227973) (lf 7674755338759085572108) (lf 3227973) (lf 3227973))) (node (node (lf 88858040197222780681601030) (lf 7896134284241535614992) (lf 9003002014245277368400) (lf 88858040197222780681601030)) (node (lf 7315628107) (lf 9298113889528636407886) (lf 7315628107) (lf 7315628107)) (node (lf 68727597867123) (lf 909834889686761540) (lf 68727597867123) (lf 68727597867123)) (node (lf 3506557) (lf 8707745989688981749780) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p30618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x298c0398391034204dc81a801d01023aaa99cc4a1266f185499ac3a925aa1f92999c0fd262539ce531832506520de456588eb16424af44ed839100e606847399035214e42c432d90b2a06b0a049168b709ce7094c0fa80491ce53c668149035064a3c645e3902b0cba40c4686902914c60ca409d84a7246a2eec962933189c22f0a91fc7450e613c665e3902b0cba40c432d90331a123e4c1948acb02fa0d5c78c8ba507224b14126819d247e150a997c06726564a2213ac6ad04ea06e2996c06f07814cae06480c500590ea61cb83a8a65314ec2b2532788fe126424a8ffaa64b126424a8faca6470dec060922ca64305a40c351e5891a479205ec0bd03714c7e0e187cf030e1c3e3bc870ea12f19241a1507da12e41f47ce848720fd4c7627484e509b62a6a98dc5c50b091fb63f787eca633019402380809f0b0fec20a8f84a62f0e5c020811b07520a5407c877aa62b400424091e8a40740848f6848b24054c4e1cb804102624b2c1d45311874a0e7c25e530f8d7a16f433f530d9a0e397c2458e20915b22b4434807310794c2e9328584a6130e8c2d78584868b0ddc1a24e858092019404047438ed61d0a739ceb11d0a05f4739530780ae0eb2982c10d08e94c0e00c802101014c0600e8080a5ff0194107446f8aaa155c23752fd846e0d0a14ac1df05294bee3248344a12f425c7d184831f49425e24e848b212d499635e926488e70e9423946e18f821b82105c1e304154be6059826e868f0ddc1a352f786ee19241a352f58d621824330427d86f609f2979c27925e317342c244f1898a13c2977c1dd010a08d2976c44f0d8615a2975c24f01e14ba60af81591e154b9e3638392a5cb4b949738f7707f63e3a973d2e525ce0fe47bc52e787fe4b967c18f8108223dc2971c40d08120fdc8ec52e1a5c23b0406c8f38a5c3036c06e8e74a5bf3eec0ac8ec0a5bb299c96e92df17320c745ce52df86060c2c5d552dd94ce298c52c830514b54b6e0298136a5b310041fe91eaa5af07740448234a5ab1f043c152d380ae07d2968c0ff007e0b3c2469237259f48c409846fd8f821bf2966c6770c394b2e3c286ff8ed61bfa964c3750d8e07541c752c78d821a02962c6c703aa4852961c0c101e94b063609214a57f1ad41c152bd83a2485295dc587257300d492152b78e721c6a95ac5e3093203f40988295256703e437a52a78d8e4a9a958c15f02b23f62957c159093204c2956c089046503e63f9874881e703e40d080f2a5570784954c05303e94a9e2a981d50ad14a9610f821920594a8e822821521514a8695091e10b1a4802950c5870b12478a94fc11708ed0b661b882d8a53b1b6c3be529b874201a406683c0a5330b7c908529781220fa23a2c8050e894a560ac92939f2a08547d452918a9615740c2928f8f8a4a363fd87068c8719143218584a517412c85682151d914a260f1820ca50f02441f5521183c64842942d14507f644ea93cd1f523c249e48eb51f5a3ea0ff41fd8f8aa3eb47d420a8f7ea50716ac1f583e7004a192c2c252819dda3bf41fd8ef4a4ff0dd41c9527d83a203e293dc16b09f549e620183fb1ee510ce2ac80cd086549de04883eca4eb192c234850ea4e73bb477e84151cf949c693891e108263e2a938c411082e3dca937cf8923fa10548ef526d8eea1f2e3e687caa4d70da433f5269809a488c016526786ee1944932c5c50d59498e2aa83770ca61ab2930c5f9022e0a8a92fc0c103a203c292ec2bb094203f4099525b8b2e017c1dc5259842a495e0f7807924ab1c7436dc7f50db5494e2e485daa4a303b4057524f82164922926c4512451492e32b8544a493013409b52478d961dea922c659093e185a921c1d9059607ca920c77f0fb31f9c3ec523f8ca60d1a91ec65b0c2d48ee317815105e148e62ea85d10d5948de2c782cf03e548d6317815109a548ce09992318e421bee3ee86faa45f171c2ed522d8b9209f20a0c6470a1d04ee0a08015027548ae0d2819f09a61ab423285ad0b0948a62a985688f270e8c3c9522785ca01ac1075225a44604da3c9c5af01360faa003c007000a1e4a911c109020e06e2910c7490fe61f82219c5cf0865486e1bd827a8d0b15642e784368d071a0c3498684a41b079c90647938bc60a52397c55908651b5e36b872e8f1f1f043c747878fe61e4a365c6cb0f0d1e9e0f081f48f130e7c90d47398fe61ce2001c00700061674119474f87fe44c2368c6d10f4d1d2e368874e8d9b1b343c447298e521fd43a5521f8fea1ca290ecf3b04a23d1290dc4b5075909de1bd82769efb0f147be474d8e521fd439d47278fe61c9a39ec74d0fce1cf290cc1c90a961104039855d01ca485e3e486f18fbe1bc20a7c14b029e00b20a4c14d029200b290ac3750721484e059828301c54846037820e97931d8440287f6870b0db41c24a67a4222f2418b82ff14cd2f269088bc905fa2a02908c31105f20c3c536520f89ce139426c8a9ca41b042c2f782a2a2af455c8d184152321455e20183fd23313db620a91b683df07640f74f49a2ae483c9064f1f9e923c7c15c8f6ca41f483c83b82ab22b9455e8ab82c105520af4830520f855e0b1482b520da41a455e8ab82b5059641528abd0710562455a906d06322a20ae48c6520b80ce01ac0dc520980a20eb2903c04d027d39c60198039007e39c2902c1cf0705) (ReplayFast.packedGroup 6 0x2f0c2958fad02b23c1c74d8ea50bc64bf205ecfad064a2b2c5908bc7023602f47c982df1f2e178c2f38fa71f4612942b293411f4902f61928acb017a011c9808136823717745e3811b1f260b7c7cb85e30c3a3e9a08dc0bd13b601cc74b82df1d36178c2f38ea9095a3a8a05ecfad1da22f0c2958f07095a129c818909d05be178c82f4007978e001c0fa8e850726046c7cc902914c6056474e8d1911d649fc0cf81d5178613845dd92ff0c5e0f3426a407f80fe02f22b4c0fd052a4acc099427582462eda0b9c0f700ce4a2208dce85000e2f1c0fa839314c63eb41c483251596046c3118bb702463e4c7d382e705ca139c26e849517862eec7ce85690786135205eced1178623bc4758f0709c22eec2338151005a05cc05e411b978e2c84531832507122b2c08d81bd1f5a0dd41b18ba506de05a447689db04ea3e4c6859025206a055414080b116e2066c06692ed0e222ec45e18805087e1acc29585a18f86157213aca631f5a0c9447582e705ca01940408013002a01141068bbb25da4cc2106d23508c61194106817904ea06e432a82710b42096a476cfad06ea23ac7688bc311da3c1c2708bbb08ce18bc0a88465259123b67d682e705ca1d267688bc300fa01fc47788eb1e0e13845dd846709aa00b41e5820d01564b0a08dc4791f5a0b4c47692eb05be41cc4ed80731d063a6c08d82950ea21d2497687c10fe62f0c3d487e10a66138422e86151d4a3a8c97ec4a51d514bae7c981591d2d41ce23c8fad05a641cc7418e9b262e3c1c74f84a30a663a92839cfad20e615945e1852b02b23e92839cfad02b23c1c25284a31f4e4cf47ce439386ea41cc81492eb03a20e4a975ca63268e2c82381c7ef0e0541ce1c4832516423b940239073026d4b2615282f4a0e7298c7d6804720e549f65318fad008e0e24192813720e700740868f0701013eb62ab855326622eea689cacb1a2604ea772ca6306960d8c5d28acb027605a47d68c4b0e023b947524701837a046428a84a7030e48d43838bbb0ff6051c38081609f5b01cc4ed8fad20e6155469d8521178141ce7d68f070aca12b42558bc30a56427499e907e9f5b12c425384b31e0e351c99e8d229e0f48d45dd84e117863b4622885689a27344c74c8ed1209e3b962b293409da312cc2589053267a4112742cbab03ea001c590832904f7345c820828504fe0e444ed8b7104961724060827a8e6b043409f41f5800e07d439a837514c62c841218393034207444ed80731d1e42947428ec09d1f0a045b885c904f51cd600381f52552298c1a58bc717560db435a81c707061dc43f78735164209441c88fbb02b208921c8c28504fe276c5b8845324a507d69548391064a0de4194838914c623ac5908243049e0944747861d0bd217bc2f581f50022012476882f5035e4bac4ed8073206a3aaa768c8eb041a172413d81b70d593a3e565847906520c9453188eb25a623bc59084bd09823a3c768811f1dca07d40248f0716e20a044ed8fab88a649f2783c37904ee09e497981af0d4617e417a4ee5a1664cdc8544ed19f623c1c7d68615007a4cd2747c32506f223ac17382e503ea004410685c924a609ec22781a9036e150c27f82749ce73afc98b8ec48e271c4c0cd43918c462edc194838914c623ac969824f1596048c1c893251f610e46475839103ea1e0e00892888723298c47592d316420e4474292c309ce11445e14391a4be276c0398e8f092a3a52135c4e11775001e7398ed106ea0e340038e731dca3b44531862316422f1c192878315960dd413582df257a276c1c89025034240d23c1c2d308f240ac7cd82df20ae03f414a87510f821e0c7d59073247f01041d44fab895e12a47d5506da5960ea2772c623178e12cc2568ed11dca4b248368bc30a562b2a772ca63064a3eac91f8d0d1dc948fe19282df26893eae68e8ee5a46a2eec2708bc303aa1592768d343178d39ce003862308f223ac5908bc70c3a4b4c2f785eb03ea4aac008804914c639cc1ba92bd13b60e341c88073064a0674169834515962e941ab8e8d1dca4c5c7684e7394c611e45d583291ce63abc0ac8faa9ce723ac107820d05a60de497e8ba506a246147eb9151262e2b2a003cbc71ce64ce4003934306ea0e349a18a6316420c9416982df26922b2c135c37506ae2e9495e89db072201cc0ce933f06822dc41158373050202cc135923f04494d2683b8f9b20ae03f414a87490fe61f8430a81231595001e5318b2126860dd4003838f03a24d1e98c89db00e63a72003d343064a0b7c003934595960dd45318b2106ae2e9495e931913b60e44039819d1d324cfc1408b70800f0c9416f82d320ee415c09d84790c2a1f843f287f30f821d243c18295000e0ea407d907300aa04da9a1cbab0652418c1ae8aca8eb71fbc3ad53418a562f0a99cce73178e4aa499c533d892a4cf2954c8eb25514cfe11b8340a6734cfc5d5832911d64b4c5318acb06ba46148c68fd7023e4ce299fc375071a23ac19282df05a6298c1ba92d316424af44ed8e85072201cc0ce8acb267e3a5476c8ef102464c5a99fd33f1dca3a3476884a1262d4cfe1ab865b174a0d0412382451d263c660be8e809ce723ac5e38f191ce6431485d865b2186094c0fa8f2d00923abc85280d713b64cee22980f29ce739cc029933b06514cf601b9336a6772c841ba92bd13b6)) (q (ReplayFast.packedGroup 6 0x1c0fb838906ea0bdc5e38b211f5a055439b84f902762edc0918f9489f306f45e3807f13b64b4c5e186b30a5613845dd81510c5e3a8c27c84630c7a2f0239bca63000e07dc5e3927d0e6e188c5db81231f4e12541e98f9c8e6f298c0de832507120dd4590834b06c62e940b4863f0e6e276c140903516e203342e492d3176209e45e1843f188b08ac359852b0ecf157419a87670f9d1cde7d6807e82ab298c56581f702aa3a64689929482ab298c0de81f706ea0d2c10c8c49188a3b941b18e83174a055409181690c7e2edc39b89db050240d45b880b10b921c4c13c876304560cd239bcfad1e0e41cc106c1170bf20a92003c38905ee2f1c1a58007041a3b443d3825106c601245658ba505ee2c8417289db0e6e1d260398a628e6f089c306cecd0b123b12113c1bf05022dc42e492d30fde2f0c21c86b30a56089c2ae87cb0e6d16865e38623176e183482942e5a49a49ec0e18bc2841b2b2c5e38a63041a188c09d826b976e18340918fa6841b298c7d6832515960e241ba8bc716421684106902500fe276c140903516e201842e482790102092c02590330b1240b203fd24d1e0e01fc5e1846504d508365908bc71596298c19285a11f5a0e2417382e500ca1d240408013002a01149768bc306ea23ac1b1820d04d516860de838906960d8c5d2927b13b601cc74b82e705ca1682948cfad1d3201cc0ac89db1f2a49347838bc3094e14ac82745a19f5a06f41a58363174a18fc93d85a0a50713e45dd527b8c7e05a49268bc30d6614ac93d87ff0f961c342ae818908720274079527b8cc2161c331522b83ca48aa938c1e3261549be1bd92f2a4cb077c95a525d83864a4292cc03524b149160f1932ea4874c9c98a5237a54a4a8a909c033255d48162c39244901349c4937480786ee4cfa402c5532651200e20192d88ff7191493247f986e64be21b6c36d257d1fd60ec92d08fe7167c95647ef8d8a176a3f3c54d24f51f8e01f92368fbf163c92147cd87464a0a3e0c04124b907ae0ec81ea870f0db41c3426d86e609b211ac1dd046908ce0ee823287bf0e6c1ef47bd8396484a2aec54b0ab90ece1cc83b287730e641dc42db86e20b6a102c1db040908060ed82008407076c10141ff83b607fa137c37304dd0b761b882dc85af0dc416b41f183b207c20f6c1d903d908c60ee823083e707640f9429783be0a5a3bcc36d24090e0e1b6838287030db41c0445d873a11721dac39907690ede1cc83b688b30e7422c4461873a118222dc39d08b513de2a684f689f7153427d441f8aa2107a38ac7790e291dde3bc87768ecf1de43b3475f8ef21d7a0cdc7cd03351c363e6870c8f3f1f343cf476b8f9a1ef2379c7cd0de5003e3b5800e8e4b1dac39246e38ed61b8a3a9c76b0ea51b4e3e086d28f671f043d946eb8f821baa3d4c7c10f511e763ef879c8eab1fbc3aa47dd8ff61fe23dbc7fb0f6d1d8e3fd87628fa320143e846d5900a1b523dac8050f691e6640287988ec320143b04757900a1d5a3eac7dd0fc51ec63ee87b08f2b1f9c3ca47698fce1da23a3c7e70e8d1b9e3f386e68f5f1fd43d745798fe615e2364c7f30d911e8e3f987a28d23201c34847d390121a423e8c8030d2115e63e885788e331f542bc47178fa615e20cdc71703351c5638c819a8e231c540cd46d58e22066a007c6d5001d1b4e369800e8d9f1b3c00746c98d92003a383c1c30a9615743e287fb0e0e05a40c387f90c7e19843e188050ec20aec19952d780aa12c41d6433186de0cc2199c36f06650cd61b78334883b154420e44218aa2108222fc39d08bd425e1bb9096828315540a052d38aa64bb2964c1d525cd4b0e0f192fea4130e7c904529f873e4c1a94bc1e526114a1e1bb92faa4ef0e9498252758b3e4b5a930c1d12585496e1d19296a47717e494f5235874649da916c3a3250d489e1cc925aa13b155493a505f86f648b213cc37b04f110de2ac84369f4b0e8c904450b8aaa142a1d6c39f07590fbe1d183ee87d30e8c1f443e787460f9a218c559086110be2ac842e886b156421a42ef86f20bba179c37905e50bd61bc82f486930ddc1a4434386ee0d0a1a0c3770681083e0f1820e853f079c14f42a383ce0a8a23bc3a508ed11c61d284708413078c10444d78aae135a26ac55709a9134e2ab84d285db0de417642f186f20bc2153c1e7054d0a860f382a0854b079c152424183ca09021e0c3a107810fae1d183ea87db0e8c1f64475874a11d2267c557099d13462ab84d0871b0dd41c6438f86ea0e3a2b2c5530ac9144e2aa85128a1f1554287450d8aaa1432288c5550a21158e2a985628ac3154c2b045678aa6159a7d1c3a1265911be1d2846e9da307849694ea38aae48d2742c1e724c1342e1bc923a91db078c913460180aa1e2205ec0bd14c50e4e2f18660817b02f40facacb178e188c5db813b024618047d340bd9f5a0c94565838906ea17744758b21017a07d41c9902500fe276c81a81af00c202049768363002a2f0c15284e105ea18bc5dd407f91d63b4403e8f0700fe2f0c2708bbb0c5e054423392c887273eb41928acb037a0e245e3863b05ce0b941c985a193b64bb45e186b30a5609ac27cc54b246a118c26a845717820eec0b584f917621ed421f88050b410e4e7d6874883eb04641c485dd178e4bac16f811b13b601cc74d85e30c3a3aa208dcfad1da2) (ReplayFast.packedGroup 6 0x2f043298346a66f06fc35d855d0f921bc499a8b710e6203841a780b110022e9299ac0b305060382998c52b0d661572997c2370d261a5c1a381a910014cb6400869f068d4ca631f8334a64b1ad498bc3850cc61f3e3ee876e8c93192420f83d907b62f0429b87cea62b1c943c2530b889e494a984c64107b613ea983c23b0b614c1635f863aa60302ec21052ff8872158297ec6530a2505960b28186a5f702b4055802ca5f305a429581c30f8a4a340538188a5e70a0c05992eaa5db013405752eb870a3eac07052d98c9a4b62973c0bf01ed4b660b7829d06913eb60608801846e486a3e7c1770a211c4e94687128453198c112c70f1001001e5658fad044a1af4003822917862c841a581c30a524b645d586bb0e62157410e87cf0eee1de296cc369044b3eb41148bc3044a2eac0e78bc716420d2c29387310b420daa968c16d09f541ce120825a9f5b08a45e1907304522f0c624c43908762ec42e380c3086a0eec7d6422584522f0c5e38c4904494afe0329288989308a45e1907318924afa964d28905e94afe1148bc303a210ec5d885c701864ad621a83cd01ed02f605e855c989310e41148bc3178e089629386c5000e07a43598acb03860892114c6c318921d9c590822917554abe361860ca52b2eac94a8b2098932c843b38bab06d616841a592ae8ecf113c9534229959607041a5863b13b631240538a630e0208a403987750de61c343b352af97562f1c35a8acb03820e143ba870d0de614cc5908a63255a276c05380730ecf1d9c06f52ad83a64b4a954c4630a154a960b58521254718f427d529594c60ca418c9116a523048c0c35283877610d493ec6a309a90896112855ca4db0cd4115921a9f5b2eec2708a629f571bcc3ba4f078182486a689c6bb07092e7606083928e631aec1c28391a4da1572003cacb173a2f0c2948b21000e2b2c5ce8bc314c60e444ed8c4900e6070c1a58441014e486407286bb0dde2eac9468365031205a45d24391973a2f0c56585290e620e44229904f22863b44127913108123d0a1c8c007164216f41c8473194c6001c590867b0722114c39881d117560ca418c9041223a445c768824f081e20162038f3c8e670624947855c8e63001c5658b9d1786298c590867b0722070c28a84530e660d2c1b4836717560ca45d28381223a445c0b48775081e1c340c4439187221cc2114c0730a2a06f440281d517561c043ba86f304521582402c8050a5e2eda624c2850e6131160e985648e670bdc18c927f17551cc61b48baa8e030c6414283808c771144306c1d3245108a621c82288b430a1413f89db16e213e606082370727172490d427b8b9e486a114c0a701c9089e2e1826e844b1f143ee928d0f861d841a58363174a05a431f83350312198c115809d0b66096a0fac6d10f01046e1fe907a800f001c13d800715962e745e18bc702362c842d0852b24fe0744306411b94c62c845e38007159616845ce8c48817b198c03fc7dd0f89001e53182f706520c941c4807f017a2e745e1800709ce2eda003c00706ea2b2c5ce8bc3178e14ac3598b2106960d8c1278ba502d2046c0fa8fab13b601cc11441f5964201c411281f709f1046e31d87310e661d843ee8393066502f603f832907120dd41928acb000e2c8405e81f503ee2f1c27c929080ff0ca41c482f715962f1c03f8b21049e094408d89db050201cc5b8822703ee311208dce731f5501fe1948acb173a2f0c5e38007017a07d4590832903ee08641c483250a561c046898b2106c6086403f8fad0bba3a0c2708f0702362eec23382a48e033eb41948363174a05a419282f706961c0493e8ea4973b2e74941827b84f62eaa941cb9d24f70dd49644b9d86520e249694007973a2eac003827aa49b1d0c38c427b84f6298a839c44113b509ee590831904f63b44127825107223b9688e9111082a3ce25cec007178e3b945908acb0b4249fc0ea81d1178614ac306cb2114c6276c0398e731d823b2c18384e709c2056c5ce8bb717761834743406180c2018c0dc50358da61c5a816c19b0fa53b965908bc7000e2b2c2d08a6324fe0754624cbc3208214ac183904f18922e72747c5c70869312627384e102b62edc5dd860d1f291d9e0ca81888e93006c040460d894e3a8a2d0c375069649fc96481bb034207445e189db0d6614ac1408e8f16e208ac1b1824b174a494c0b4863f08721d9a003c00706510b961dd84d484d718f43f341558c5e3a8c23282f5022e0a92003c00703ee0e245e38b2106962b2c0aa826b1da21e9c128836300922e94624860d0f4e012459082e50e92276a135cacb03ee0e241ba8b2114c60c94772826b09f21682135cb21071207dc53183251dca2f1c93e807f0c4609aa03fcb2103ee3eb41ba902d16e20a0403f502d9f5a0dd45908c4500ff01fc4ed4ee5978e3b9494885a09dcb0d2c1b18ba505ca344e4ed828116e231160df8375069640d406683630b924b4c5d88ba504f22f0c21f81690c7e31120aacacb000e07dc531832502aa4aa46898e7380921e9a27cd2d3178613e427085571775344e7688b211892344c3118bb702463f1c743933d1f7d344e7688389178e2c849698bc30a561acc23c82d3037a093c1b18ba50c7e3eac4ed807318a23a1c73984e105c60b849414c49849e090c7d589db05022dc439bc5c904f105561928a631596))) (q (q (ReplayFast.packedGroup 6 0x35943fa8319272d4e9630a939b8faa1c826a4d3991a120de41ba939b06f20c1c1ba8b9916220dec6a453a386ee0de414f939d802a1e9a9ccc30706f20dec1ba939917322c446a4cd4916cd0c1e1bc837506420c1a6a8c5ed24ed0c1e9ce83751aa24e8c180830714b54e8e51b830316294e861bc939f86ea0c829ced39d273234229ced3951a9e0de41ba939b85564e5a9ccd3951a9e0de41ba92ab198e0ab49cbc3211aa1352613f8d48a72b0ddc1bc82a1053e4d5c2f78015198e1e9c6b282cf1a114e4e22486489d1f1134747539186de18fc3e8538f83ca078c13c45f38bee17ca9c6c63f0cc54e2e7ef91ab059e41aa5d5c02d26562eaa9c4c03f03d54e0e05381bf031131163618c44a7032b449c18bd30a764e029c3c6c90dea04c29c2c1a70a254cfe05d933ea7072f542758a6ea7032f5c1af8b9e80ff146431e86b303864cc41af807ea6ff01ec9bed25503e13eae0bb86530a1d059e7d583868147028c0b38188a6f705a431f8332a5ef0d9c97b53798a5606229bbc52b04514dd62c883a884530d5c1145373829e1352934c08f03ca49a29b8c629061618da16dc30b028a18a416d536f89c613a460b433582d20d5c31f8334a3ef054426b51d98c7a02f208ad2e51006476420a91f68223045408881b8a6db137c5164af98a4e14a428b8af895df118c26745238a4e14a42918aeea6d7071c1ad86b5061e0e0a9b4d369143a10ec5025369888210f4607534f8196171c9a753678c9a19442c253658b9e033421a52d1a6ae3d22689c1cf1a250cd63b083348c83190496852178bde187a384c0b5037e10fc998921701c10326064820704f9035623184d281a705a41b781bf01aa060c06980d70e221c0c0b040d58e121c1438186d501aa05829a8c5cf26a14d8e3638564a6c304840de8186a6bf18f4331535d978e061a9adc2b91d9d4d663ce87c8a6af042c14f535582a2135203fc07f0cc102f635980bca6a70e941d1850ca6a3033413e533d8f861572996c7150f414be615282f0a55f1c340c352958d261a5c942c511225306a43974c49844a06225e3c70d0ec908a60b4863f045206225e1c2250cc11c1e2958706975708e490d4b21835214424edc4631d451cc61b1932c84f7033413d46ed8da61d020b2c11d02c903961269252800f1bb45e186c301ca10e4003860d13b51bb6003873113b5001e00386ed17560a145904bc1847a0d1a5d8c37726790186023806100592dc60238acb80c20202531c1a901ed001e0038a63255a2f0a531c0070e6331240724007800e276c0728439088210f45e18bb10d86171c13ac5bd0bb5001e4ed8b7117562b2c0038bc706ba09d4299912884eb1cc45e18acb16e22eac0e092190eea1c341ae8515014e06240c6816b1782298c29a827496e34d5437689da8e63110407246ed81ca1bb40ea844117851bb63628007242916860e7873082ab042c09e40e5800e03942d086ed25822eac0aa88ef16e209fc5904ba5a50a44ba376c0e502aa168400392c1252916865658bc701ca001c9a880e502aa16849578bc28b432b2c5e3935717561ad429993530dda15743e2928d0fba2e9404e92f90b412e965d586b502aa001c9ac86630c7e16865d285a116414d667b385b3082a098476891b8a6af03949aac00726954d4e0728155000e449c9a8c35d26962eaa376c00703860704376534f877a10d29a6c12303094ce63db87c4a62b0e145dbc18911d71c343ba4773a62a0ea2324c6c3245103960728bab13b61dcc0aa8acb0c920a0c5b885c911de2f1c475809d176e2f0c3619253049a486c997c1a124512ede998852b267123ae0aa88ef11d62f1a477c6bd0b7a494a475c00706ba029c7b34649959603945d58155000e449c1ae834f178e2e943248b71046e4bdc0d483928c93276c56580e51756001c0aa912706ba2f1c9a7809d0ee64cd437887c911d62f0c35f85bd0bb6171c3248bb091d71aec294855c81cb276c56580070d8a4b145e1815501ca23ac5b89253265a16f45d28bbb178d23ae1408b2081cb1dcc00392c517861b1453188eb0f921bc4997809d01ca01cc59048eb82aa001c47788eb26622f1c2de85db0d3e4c3c2738bb70c324c6a997c15526994cb69978237242a06740d0932ca69f0554565934d814e3d020aac45302a94d2e36292bca6931d2c367534784564ca60b4835726514b060e892c0a68b1edc3cd534387fa44ca9a0c3db267f170c20f533d8c9a0d142f9c5f30d594cde362921484db170c1364773800e072c0e686ed97564b145e146898bd2187a0aac44f02a919264ed80b5000e4b145d58acb014e06fc07086ed0dde1bc43cc928d0ee648645e38649174a0d3c97c83850d12107c2de83ff225519260df8007258a2eac05a80a701c21bc43b99219178e1bb43cc86490b7e170c5b88237100206a497b52f982d20d3c0c4521986ba1ad41c2415595962f0c29489db014e06fc590815517560a1435d93370aba17243e48b710de24cd20aacb2115962f0c29489db014e06fc00388ef11d60dd43629215071a06740cf81a1034a298c192815516e2172482f82e70d5a20045d28bbb0c862f1a5ddc1bf26620d5c97c415580e6001c14080b32432039434486b30dda2f1c3a2826d0ff208ac0fb84e709c24bdc5db815517754ce63e2928d037e001c1ae92f903122e940b1816b046e) (ReplayFast.packedGroup 6 0x60470584a51c210a4e01f82b701fa0c1c2bc8200845b3214563822d05252e6e2c785e303e20a54394c0f90e3508065cd871b03e215bc2b582950e5208025cdc72701f230fa2bcc24928010a4e64e87171b5e337c15b837b05262db41248d7927fe0c1a149ccdf0932124c70e8d0f1c2108b65638c850e2e15e463f84970e2e324c1168c8d01fa0adc2c88043072e0c1c1bb837906f62e6c5d08b6d052607e40f8871b0e4a07f265bc3fb196d08b607e82b7092e0c1c1bb837906f62e6c5d0822d16d915e62bc848f0af2125c67d8d0f092a340a67ac1c1262915e61248579199609246b782b719d7164402193aa8af333ac2bc8cd31b860b3c6c2830706f609945b64ceb8af22dcc67a422d845a34d25b9c2b9056e340a2bccb730af2343c1fc8cfa8af30fec2bc8cea9a6b1644021839703b607e40fd93b499d709546e04b7396e6164402183971b6e34d46754b7396e6095467f8dc10af3164402182b70af133d62c880430af30e5c2bc4b739a7a334c6a1871b0f46104467d86790a8a13cc27e8cf5020a2dca6a1c59100860de41ba81f305560c8c66b4d3d8b22010c1cb8d0f1a5e34d615b857983e615e438d4d2f882236f2687c37706ea19e41b54b738bce117a563cc850e2e2b1c6d58de319b6010c2c882b716e61c8c96a83a9092e336a3e9d3bd0fa515e618381db06ee0de41bd8b9b17422db4149857896e70c1c0f882111b192b1e642871716e632746498c7f0086164415881f30e361c9456341fd860e076c1bb837b03f92b1e07e839715822b1c687832d0e323232687c397060e076c1bb837b16d207ec364808327e51c6618381db06ee0dec1ba8293069e2dac0fec1fd03f61c64364859901060902563c497158d2dce64287171a1e337c38b8daf05620c1c1bb837b16e635e419693ff16d12dce07e803f05624f3c9fe94031bfe385c2cc857b0736162c0f9871b0e4a03e45b986571a5d2dce18381db06f6188470e85e30cb61c6414a81fd16e534be01f82b1060e162c0f987230e3e1b843ec8d2f1af24f3c6ff8d9104220fd470283c907aa4fe49dc8c5a9a5f16742da4d25801a0a5a687c3771a1e34bc66982b117420cb46924d2f8b22010c695c2c92755343e687849719a5343e68784971a4b332c9e793fd19d60fec67f4d0f85620cb41bb8379172e0c1c1bd8b6903f22c4a3a9c7530e31330e2d98258990b4f849d08d169733108c04884fd07d12b061bb837906ea2e5c5cc834f158131e607e804102624acc14a4c3f840215d414a4717987e31e49d18c85273234d468f837706f20dec14f9357054203ec0118cc30bba15ec2f782411a1e350c12a8d3d0b3a34ac1cb830703b61c5c2cb84071a4a0f246974d2b89161ea422f84f307f648d46954d4386ee15ec1bd82411a1e350c66183071a360b349ea82651a214f561bb837b06ea2da45b5834f157132be1bd8375057e32ba9cac6fd27f532f63938202995f0dfc5b54c79987e31e42c685871a3e32741298e1698f330fc1bb8379281216249ca8d43197a094c7344c3f851a30fc2c8858f27a530fe61f93d518f2503ca038c3f27aa31fc9cc8caf008650441838211191d4f561bb8379053e396e00a8023015d33961d481f508b930fe9f0940f0086501c9cc9415187e32bc63f941118f34f2465e4c3f808630fc6728c7909420b3c9ea4c79a79203449cc83071cb631e4245941699cb30fc0769399279206c434d81a30d4e134c25e922919c95046167941103e1339624b8b4b169a13845204c3fa73206c43538cf52792340c2449419187e134c25e8b4b079a3392a0cd39919ea4f24681848901a20c1ca0bc05b27d15056183821106f20dd41908d88a81f501c9cc828d060e382c66f803f281e5024a0881f1282708446c854118bc2123407f871b0e461c843d186fd0faa117409884e30c29503e16793d2a47b12342f0923ca81b1854a05c4e308b9502614693d2a80f0ddc1bc93568af307f41178578a80b07c410882131b11500e1bb837b27a150066bc93ff84ca36429fec37706f616949e853fb82b604c261dcc3b006e00c464e4c3b98b600f461d53f998b601746fc53f7a4aa4e229fac5ed08e54fce1bb837b27c94fc600e8011026d4f6e0af93daa7df4a741d453ed810a021c6bc93cf1bfd4fae021877303dd4fa601b83a9253a01e29f3c04327a94f9613082570b4a09029f1c59f249a49d29f0c37906ea4b72388c75b0e214f7e2d1922ca7bb19d430d533389424cca9edc05d00f54f6606b8078a7af15ec30e53d58ee607c29e9c37706f238749ca8daea7a3023c12053cf86ee0dec9e6c5af01360902672ccf5098a33929e5c01507594ed6364871b03e10c1e9da8306a7930ddc1bc9394a78f0ee42ba845ca78b1b443c653c389c613ac50953c1942a263c2708a1ca77f131454e53bd8aa202ec0cd53bb80f61b6c38e81eea773056403d53b78da61c8a9dac37906f6082a9d9c5a324694ec600d80aea75f057c03d53ad88461e4a9d5c77303e54ea627e9234a74f12bc904539986ee0de408b85f9054d4e5e3ec85b4a72b17bc1504ba7869e2e9a977c4b302753596011813c9ab716749774d4f8bda187a561cac515860d445664d49807e04c491881f09a13179c082845c998f12b439a430786ee0de41ba8307273234246a48d4f05423a149ab93950bde356c6638b991622)) (q (ReplayFast.packedGroup 6 0x52061128186a8ff1844003547d8c12181c58c4173a57e05caa3cc1c50242029ca3c547b82a20bd2a3cc35f211951de29480a71f1151d627189b6a63f4c7c2ae51bda37a42547d082bb20b93aa62708b56831f063c7545473a8ba350aa38c19d0a1d51be0d382f4a8db0514a1944738a22142c0b884728ef314a43bc4fcf8d761de61c887789f3f3f3c7cf546b8a6e14429bed37d00e94e5e3c99157a2ae3d7c7a983fb1ead4d7e1fd8e75245a3b7a65ec15105e51f6e65e871a8faf4e5c38f40038fae1f6c39c8725000607ba6a1c5971a854a3e0e0835d06d934d60b58c4926bd063e0f48d351d2a0adc76c418b8316063c0c6508d8a564cc4947818c8e0f1acc38350879f464a6c13b505b80d6083a74bc223042e3a5a7cfd0871f3e0aec82d5081841a0bd2795d0811e560ff4846546988ce00b284dc177069141fe83f908d21020fe484d546780de4a22754cd351d5151964bf89d928c713ac003502d8c520514816406380ca018c17a5461a12a0abc82e545f8576409a3a6c6e10e81080e3a68202a8bb1cb43c79226a8b71deca2cc6cb0771515e0e8927ea1173b8c06b8f5e884b10943c9507fa11641fc1ff9078a1170fec208908aa8ab030413b4f659eca0fec7b05453a8a641e42018f20a8a710541fd8f24a8a30ff47b551f9a3de47e41fe8f90a89f1094916544d81fa509a39fc5e70e7d1cae159872aa7c70e6c9f14baba71e2eaa975c1cb25d548f6166923c9a1f00ec68751d98a3247629bcc1c326f14bce0e592f28e0f0d54383526585764992a25c4952875483e98e920ea853146ca1453bd807607ba9a0c37327794c2605d934082db05b4984533583964cd2380c1c50e015126362927e9b87171c6e1537b86ae4dea90cc1c124314cc60e193308fe707743f947798d761de26a8c4ad1aa13a3e0618e8ea69f11149a75447833a06a407a5445a88a511c48e834f1129511e1a8835d10f55116484893328870d5c43f5441810a50fe2ce8232a87b125c1d4543b8b1a0ea2a1cc4fd07d950de0298138a86b488c09f53558c5e4d52a19c62905b14d66047808b243510862ae9359084150c6011801501de02ba8e3c6a30d3e17ec98d406980d206e28ded1bd056e0b3c8bd51bda0320ae47e84fcf9f9e0ae415b90069f9f3f3c1679170a36f0c1c10a8211189d217e2f982a490bb217442f858492bf257c270896e97532ea420883fb238d2ea68de83ff236d2b662a5854f185129e656c94311752048453c54318252048c52d4ad9944e2b140928ad8a85f0d341a78ac8a41f483c551920f09ba30a29b1d01521220b3c8ff52c186d24b022e5c5cb0b0907560ea9362a85b074c22a80f4a4db058c0d4926ca85305aca14542b8386061aa14c1c30311509e2f18294a84b0b3c15d8d14a8474d5c03b4ce580863392a10c4c51a11507e07e82b7262550762f7861ca837090c90d52b780020ea23f1c1d90fc64adc3f95419866e486aa0bc78f0e45502e2ab855928154946022808f24a14e6e24686148def4e6c0f846db8db61bdaa0ac03f0261504e39386d8a823077413287f2a6ff4dfc15582bd1b594dfe6e582b11b514d5e371879094c3016c9bf4a5f94be4d5c5304a5f89be13ac52f446f894a11ba92cc05b24b1503e0858136a81b19ec2a145418aa615542598540a62b129c98a540b9a1a3e8c69454098bde12cc9ee54058cf21882996d32d083d500e2ab85591ad23e8c718540180aa0eb26afcd5f1f4638aa9ffc5ef02160a923a5c5910e954ff60098023026d4fee2aa855924b54dbe275936e876f017c2cb83b6a7f313ac60246cf8da21b3a9f9d21506514f862a985550a7d4f56254846ea79f15ec23b53c38aaa156404d85af07dd150633c8540a78317bc15253b580260eb29d5c5570aaa48ea9d1d27f14cd09b605d826ca7334b2c096477d89de1ebc3be539584ca080a9abc4e317714c562ab855526294c5e08592da88df17b42375315821a11c23b9c5e301fa0ea43bd87850f0203e437f8772a4770e9491d52b3859e07c291ac5550ab248ce2d183e68ccb1acc33251f78ca605dc1a34e9b86ba0d5c5374e898ad60ea26e6c6b50c7a4c5a6e1c445086936f69e193c09b6f1bf43d4940b0261350e02f82029a7b1d8c1994d359a6a0ae415d8e829a6b3a241678e9a8dd31bec3744d2f866e0b7c14f4d2b8c8e142a646c2cf03b212342f080ff0fea32343f14d0f859205f491981f299f7168c1f54c8d8e361c843d187d5281931fe0ec87e2987f16bc1f64ba185be083a5cdc2df05452dce31791f68e97010c0f9473f820a0ac414b872903e51cae01f832d01fa08d439f87390e961c6c14b856f03e50a2610182890e8e1caa563c591008607ba2bcc4fd24ed0a4e0219374845b321438b822d052615e45638b7305620adc66d4ac78b22010c23c8cd31a5636aa3b9c7d5052e1f041ab86168af30a4c1168c850e2e4e842bc8ac70ee515e62c8804317361dcc68782550af11dce3b985910086501418347738b22010c23c8772973711e41838c9318fe325c07e82b7042607c49ca872296e711e46754ac796e6334c1678dc28af315e467f82b71b8115e62bc82b71a5d15e667d841119fd0a4e1168c850e2e32746d7830719be0a4c16a93a11b990a4e183941301fa0adc01f8b9b1c3a0a4c6f181eb01fa11e438d872301f21bf414a81330bce) (ReplayFast.packedGroup 6 0x59e0b380e2aadf00941f6556b89520eb2a16c0c12859522ea45956aaadb4e3c016932b00ca09f2ab5c007169e18445b2523183960e12095d231025555a676583ff1d8d42060a893551d46519c840511ba222446c208911caacf07e485355658d3e1a4c2ed556386520bba09ac32905e104be09a8005025d4ede0ec821500b64edc0f55561843e54d28b2c0ff01fa4592a76caab16860d5c5964ba3974653b2aafc4a119d550f6019943ca47b161c91e54ab8c5652aaa35c64728d551b6185946ca91f18aca4753018b864c02a25c037289554d62c593bc997b18bc65e544f8b4e513a38cc3530e3148ae0d1922aa65b15449964db781fe36daa65c40f07ea3d5a93cd2791f073e0c203840f07ea3dc2a64d4c92996101c2078f52a9973d6420a9192a99346a48cc84091ebd307e1fa919092bf104c2028f5890cf54d460f486390c6257c4334863a992218c271895aa99313aca64536fa6de532aaaec5a707cd3e0e7c183f70812476a7c1cf7907e23e0aaadcb6116aa138c5235559a09633ac897555789c6303a921d243264e125caaac47d203944861f89120aaa71a7c35184d72aa3069c287554f87f23dfaaa6cf2707e23c9284cd0991f4d493618d8aa28fe7167c92687f291f723ec5f94ea99d52292426f8a429d5313ac754554ba41e29045a784eb16993a9eaa6906f2a963a9aaa6d54d2a96084c75c554d9dc60854861554b8442086c8195549865a1cfa81ac05f20691d363a68078aa8f3f647f384891fc13aae1108eaaa62703fc2459312a4ab00d403b925503e5551694083f1080e3bdaaa1d09307f642228d8d5430942122c8d85543a33612348ca509989164262a7fc53929fd550602684a70e6954fe2f086169d6b54fcaa08eb51d41550610d8221205d54fe860906b042a3b8275ac2131d69435e02e805b21ad42ae02e805b2155543e2fc950eaa7b162c0f8553387ea101c89654d9aa665362a9dcf5f07ee468aa6cc1c929b12bf60e38862860b0c1457e501ba03612247fe48fb97de138c53f4305860a0c7447d42d78c520b5aa9cc1bd269954de0ac8fd6aa6b30642708a94a63b4dbc98e94cba9962a4aa99c1c9038e07045175531822e12f2a40c63f02d25202a97c09d04ad5206a408662a9e70e9400c839f005653c609b84b8a5cb04342fd4bdf81aa150a144c59705112bf6a79886895ab2bf41a8835d15a92bf657e834f17bd200e234854686670ff48d040938d561aa42d4824129e2024c0dc4193a866064c1994733839a1cca08ad2e5022a200c20b841323b520ae21d882a8e67029c2948732aa5b3d6406b8ee0aa570f6c7bf5529814e10f47b3552783ca078412b552593f60d7c4e95523841a2dcaa90c05f04094a462989290a68f1d849a34d3d82420514185828f02d252b4a36868f1a7a1d6256fc35306aa2b7aa8fc045015d52de1af94b697bb0d7c5ee418d82420632a8ec16b29a5546e29d94a5263554662278560aa2f0b2480c551582424d728a8cfd722a20adc83155138a524e0a1b6c1cf0d760db23bcc6bb0ef1544672d9248aa1f045c23a550d8a6e19f2a85d50b2a1a27e418b8984aa1b0c3c188898eaa17001c4e9831d12fd54261b58258aa0f23aca77550584ca51ca210c6b308414b1e1b492c6aa07540c1ad835d132d540e4d3835913b954060ce8566a9ff11dc25e54a18d4652842e554fd84b24854047819d29c12e3e5c68b9309c22e3a5c6c4eb09c62e32a7dc10d096d53e600b8025015d53de93f819f05e54ec600893b0a9eb396c15254a58d3e1a5ca5254878d3e1a8ca43430591f60c14427535d851e4d72a79c9310606240a144c05f051153c604b94dca9df1ae41c154ed95b62f4c1ab8bf4a9d745ec1589094a9d341d48ac82b923a1539e1fe8ffea9cb17bc15154e3818610c2a70c69f04920d14a6e54df806a495a0e4c1cf0386072451354dd8b520902a6dc4bd0a7d52c63059485152d4dcea4e93728537079c2c2829b25f52b5e1a6835906b62b5aa17c19f29612e8ea178bdd15a60d7c5d154d994fe06f456d54d783ca078412d418d86b252ec475818ca9ab09741a28240a11b070c846418383820d64a5d88eb0305534e0e08359176e52eaa68c34906d5533e2d383eaa99b023404581b89367110421d89b28673044c19c829ea997137c54854c989be2172531c19d14c5531e25c84c10bda1872a34c3a528d15316497843b1245530e18b8b14a98307940f3892921362422a57c19f295d52de31e852102d652daa5fc4eb171123ee429830b11f552f675a821f205d52ee0e08359070552e60cf92d2a96f061c112c22525e952d629c909ca94f061c0c1840d08024cfa938c6ab0d3e1aa4351931b24e207940f394a6a9670bc4177814d251152c60d780f6a95f06bc07a54a7a94e0bd2a56c35301a552ae23284d2a953067490a54838a62520aa53c1a70691529630c867ca947078c0f382ee8fef4e4431f83570fee19829aed37b06ae05a49ae54a18776523aa28d1c928a246faa4fcbb7070552761d283a1099d526e0f383a50bf21612a4cc19f24f9525e1e0806d05e952560f281e328a9524e33c8622a9230cdc14f548f88ca133aa46c58507231194751436d8a4e0d6c1c8836c8ef3073c1ac8778a917182c3048b50a9130c3c003534582da4d1498454878a26069c26b54858c0e182452e54838cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x256c1e2839f0c96570c1d5854f0a96256c1cf83e107c616149a7854f0a96256c1cf802d02e252d4615934d8c122ee2993cc3903322efc6138439078a10bc2e38bbea457153c2a5883714260eec2368b90984f11e41d680550922569427e849908fe33da5dfcbbf0aa2152c4a189410a9e300c0cc8c2717fa0eac1e283e4985f05c40164c278aa2152c5e8cbd115152fb624a849108fe384c27e8e0c977f15442a58c3903322fb45df8bfc97db152c2a8854f1806118c5f684b698170a3c5d74bed8aa2152c29c8c110aa2152c5d78609181d2f462748c0e977f303c3058bae87cb118ca478aef09a21a740d3814f0b0a0f942894b918b9610bc5c2c3e10b092d4e9c284d29423056461e4209835210ac28941998aa215342a7854b087206641048c231812567c324c4d1099e06bc35184348413082432483878a9e153461386c308720e1a324c43903322844269819f0c9128460cc84390d2a48a40cf84d10ac214543068209254e0eec2a8854d032e06443458be515ca28045448c0b181a0c741ae893fa70623ac1c14471aade1612104c4391872358435f922904122e441dd85510a9a2efa104c1a1033230e42a8854d0a9e300460a8dc302760f1499341998a9a153c21c8209033224fc6138d610d7e30542388af10c1a0054011810d14222a640578123014e320249fc439041206643618387a54e153c2a68bed0ac2183428a8a1115e22a641ae8387251a1dbc3808b52870f065c9c141998872082461c85510a9a2f441dd8c2f17f656cc2a68551087230e41048bd1077630bc5fd893f254e2f9426583a50a92065c0c881990d161afc3218ae50ac2183491485151402068c3568a89014e4d342e4870b251a2e14378876f0506037c0af8386985f10e461c820917a20eec2a8854d185e30346b0c6bf2ae930be2a88439187208245e883bb0a9a2b949538be506ba4b4c0e98a010342119449f84cb074a065c34580a70a6633d4361931b050648ac1c98b8497a32e4496992a70aa215340cb8191033e06840e984d50d2a1a8c2b09575086a14546068be518162a245728a0106ba0c74a839382972315442a68b91033e068426a86a3086a2efe5fd8c0b09d22a225c8d2290d2a1a5c35f84d52ae215442a6950117f508262a5854d12ce1544604854f18460e9421c959f26aa4d945e88b91177e307423394a1085e10d404a80cb07da00b410485a307562d6c0fc8d55080e35825dfcc390a9a152c617860b177d571e21784310d4657160d784d6a253191c2894b21885e10c434f8b208a1b142c286869f22514bf60bb92fcab87144c0d48430980b15442a78c04a8d71afca3555018aa21534ad9546b8a6e5404a355487aa8238da327d487085d192e325864f0b0957062e3872eab7f030c21a4c0597f230143038c06ab271634ac955bd8d4610a426b55bbab6e1ab2adcc017005204e26b2c0131ac956de3158584ab6b1af42ed55b39816181c60655b18816103c1d68051196556be0288091015d56b624c847f25ae33daad5c04f0f4d56a62488e12ab4f032c01655a5893233f2ad1c5a30b0956862068cb887bf15442a680890b3e0f7aacfc5510a9a153c2a58c2307763022006c00d0151567672c95411a01566e3c087b12a91566625392768af3129c2bc55938912564aacbc1f50751564e1d481f5276b15342a785e108b13416048802c987330e4682854d0a9e4ed470f80410812101420383f1197e39947358e430b464ea472e80ff0916116c3688781075216441298d44a76b30e468283d318f6565c65f93b52b25565e1e98c7b0aa2153c2a58051075a0f1423c81591c5e5656277805d0f5a1b2c1da55939cba56462a7854b02b212042778fcf0f461eb29dac40f07ee10347358e431cca168c25193b5287155260ac84eea4471ec42774fcf8a9a153c07f845a9beb1b0c2b04dc580ba0ed261ccc391c3e3f3c65f8df51c8637146a292d71cca102cac94df59872387c1f98df49b8b3f3c65f8c391c3e0f146e24fcf9872387c2068df5a5ae39926e2ce2f1872387c0488dc500aa15442a6854f0ade15ac1d983ad0f1a11e425586d108b239726e2cc391c3e37141e98c7a9b8b30e470f805500ba3f3c10f8da4987356546a28591187231ec6e28e2f00ba10241f88cbf1c8636940268091043e3f3a6e2d5951a8a30e463d95911ace01bc1d081e3008616442048405080e0fc465f8e651cd6390c0268091276600b427e8255049a042c72e8df51b0655246e24c399872102465f4c39808e30e42a4840707e239ac72185a3012248b405780c301d6488c9245595881232fc203959384a639aaac8cda50b22037492c42958bce0a52ac7c6c10719495e01880789f9f00d405780d124ad1fce0ee87f2839f073c7e7558d8b72161261fc09b187d482e90582089f3b3e7416782b91f99562e4c7860913213e767ce82bb20b156262f982a0ab0f083c17386ac978f05a49948bc7270551fea3f895712ee182c479547fa8fe255430488e2ab0b407c7ff83f9201d51fe303947eab071e4cabe83eaab0301cc0c745f18bea17c4356557f8c561ab42fa84d6aafb031490d4bc98d6218fc9948bc90cc155ee31f932917924bd2abcc5eb0bd21ab2a16c0731535089e05d822681cb2e74361845501ca50b20b3c1cb02cd55de3179080aaeb14ec2b0557387760b94ab8c1af0869) (ReplayFast.packedGroup 6 0x10b60e98562885706ac21586bf08da10b41c344738cc21f3ca77442b8a9611b42a6843903561a5434b80610bda153c2158c2288db01842f681ab0d261a542a7854b08da3eac287819d034e11cc28384d3182e2bcc2978e55090211f467e86011c25141e0d584390d2601842f6846d0997143c0ce856288e710e42b180610c3217bc34a854f0a9652ac6158af317722f6c299835f1b7e37bc147836b179e0e2c178446d887206ac03085ef0a2a19bc2368535095e11ac34781970322153c2a58c2b15e62ee4614835f25ea1ffc3868189030e10242078db11bca386415b82511a41082621782090e5d11b60d580610cde188a216c1ab00c217b434b8695087210ae1dd95c5086906ae030843915b210b42f681ab0776571a0d5c439085606ac2868ad8885b10e456c842b08da2a6423985490a9610b44a884630f5d11b61d283a30742193a216c5cb1722192c2c283e10e5e06d426586ac885706ac56c8a9908e601842a6854b0872183460e41ab95b20eec56c8061087206ac2f68648835710e42a68a990a9606ac4b38ad908e6307421580610c9212a438e893e88572a642a5854d0356259c4b48ad900c210e421595c7085e17b42e5442b87762b620d5cad9087206ac1dd8b2083572b6454c847300c215242a581ab035206d4216842b2af2141c34e850f08c6254450241ab95b210e40d5869f08d906ae21c8ad907462a6423980610a92152c0d583bb086a554c231850912a22f0a0d5c5ed0a1e069c0d595bd2af12b6654c847300c215342a7854b0872308c4ae895b182e2bd456c8c2b0c32191c2e58b8525092f0e325858507c214425dfc1a128912d169c4803f01fa4b3a56cc0611532195c2e38ad90c392bd62398a990a96153c60b854d184614e46158af315ea0d7c5dc4af580c22a64239854b0a9e305c2a68c230a72171c56c8af3185612bc28a895b0bfa1a3c0cb81910d1619843ff870d0312102420783f71c321c747004ad98a9e152c5798c2b0a9a308c2a485e92af22ee4931837506be0dac61b4a9988724bfc54c8ad90a6a35841c34ad9887201842e3854f08e62a642a68c1525fe14dc2a4861b15ea55e254cc4392452067c0d092828c1b12943d7450d89fa1eba239cad908721834239850d0a9a153c27485610a6e2a6257ac1a3245111ce239850d88f2188c03044738a9e152c306806108f211cc2868af30cea2ee4094813b15d70184680840f080e32049d38ce08a1b15342a5854f18462bcc2978def0a1a3eac5ed83531771143623c8d4e88e715342a5854f1846191c03084390cf219dc239893f1f4a56c4ad08e6088e711cc2f6850c95d305dc329834495c339642458e1895b3183456c860d00c217f4347854d032e0644345854f08724a9c5708560831b0c3c0c64ae1984a2a745f88af50a6e30b4344c35d1289183630681af08f2018434482e49413102465c4a05874610e45c844cb8d3a132c1044507836a06bc2a484390d5a0eec26b8507085d24fe49f8e13080e39824a2c53117864a4249fc405081638623d7c3bb0c911c761d195a28c1b10e42e3846d877610d2234d5790bda17a4181c1b109a506665028e3f07e23862030c19900c210e438e9229034211a41dd8dc2833301840cc84390e3a158429a85370a2a18349538551032e1a2c1818be117fe2b844fe835d014e33d41428b448607018421c871d0332158429b85150c1a11a49538c390aa211b49aa87af0606304c2748a8e860715440cb81910d16181c5f48ae9151a2f341ae8303127d11b661c819900c210e438e8561141248a40d1819d0a6e11a42a8854907422514325851308da132c5754945928a181c4a44aeba6361ab2504c4fd2b5a2fb2502c3f5080e38023d7ca070c0e2812305c43908d71a5c34a957288d30184361843900c2066461c85610a6e14d46028061033210e42b0853508d2153c60c8061087248a40d08199187211ac5f695c088d7309c1e2843088d301840cc8c390aa2153c21c846908d6181c38e8561245214dc0d08c070c161cba38ec6c300c1182e6138bec88d701840cc843908d614d46fa446b8332018421c86c30a9e4a9c5f5819703221a2c2b0860d0a2a14dc5048aeb1836029c548835d063a527a234c061033230e421c86970ac214dc29a85c7180905c623c813a80c3153c2a58bbf02e20eec0308c391772182c56c417188722efc61c819902e201845f683e38b8e10ba030c171177e066461c854f0a9601841f183bb182e12dc29c8c2b269a30a21f1c061177e153c2a584390c92305c21c8bbf02e20f5c25e8dc3008e030c065808080c305c45df81990a92153c2a58439074a1ebc1eb871d12b6305c23584690b9610bc21a83e30a1213f40d081b500c213023d7c3a502e22efc0cc854f0a9610e41dd895b182e11a42e5858507c21cbc061922b079a2d54a168c6507e231720b8cbbf0332153c2a58439073e4c9c0b887af07760ef44ad8c1708d611a41d5802d0b960f8c063872e8f5f0e7c2a7854b0e3a256c60b846b08d20eac25185cb164210d41f195a68e3b11b42318951172105c62a7854b08722efc9938c3907a60f143248c170aa205c43d2871d276a31b4713805d076a1e343d884ef02b233dc2588e550816103472c8cb104a6095469b8deb0b1e4ae20b8c54f0a9610e45df8199264e30e41e28649182e1ebc276854f0a96)) (q (ReplayFast.packedGroup 6 0xdec581819303f61c5c6d78d910d160de41bd8b01051e2bfa0fec24f1bc60cb458141eb9b220c1c10881ea83f7064c0c88d91060e027412d81fb043239cc62d41fb832635e40c88e171b221a2ca2087410dc2027418381fb18b630ec02d93d883f7064c6bc81911c2e364434594410e76487c1838d430d1d07ae7398d1e83270dec1bb93cd1bfe064470b8193080632720c9c1911c2e0dec1bb93cd1bfe0e6c6c88307013a092412287171bc6347c1168daf0422162c15881ed0e361c9407c819307fe0fd47088e0524a2316c01a95411c16179c0fe41939b220c1c1228d1f042209246f1809d0e2e36bc15881911c2e162c0f6871b0e4e1c94116837b06ee4f346ff839b07fe0fd47088e0524a2316c02d803503fe550470581050e7e1c6455c4191832236441bd8193048e094c6bc868b193a07ac6d793c9280e387466f82cd02fa2ae20f5cc9d06ee0dec19692ab19be05f455d4193832236441bb837b1a3e064c34585a5049a090464e81eb05960ac49e941eb9a3e00ec0118307042207ac38d87230dd60a446d793fd03f507f608281fd052907ee1bd83770d164f346ff808707360c1c0ed837906ea337c0be80fd01521b2414181fb159d064e68f819106ee0dec0c98d79279a16941268dff048232741cd8087193a00ec0118d91060e08441488daf05620a1c0f582010e36002c39381fe85230ddc1bc829e850f32746c8837706f60ac45b48307042200ec15881eb0e361c9c6a18df905224edc62d86db0e3e1d1c39186eb050e0d3c05441939a3e0d2c1bb837b0456095c04e87171b5e0cb41588b68832336441838de3049635e4345819118b6016c10c825504a2327461d81931a3d06466c88de304960c1c12a8251193a347c9f6803b03211b6e06d83cb1c0906460c8805f0d1f0f346fc41919af20c1c345821103211a2e18382651af1193e1d38809081210147c74301860207e485245078c9e141c9fd9235196a103c73145079c76141c73183f50c9d141e2838d3b04a6193c1fb8cb48c9f193c7254689810a1b22327c3cf1c2a141c69d864f1c761a24731825307fa32d2344c64f1c760f3c1fd8e148c9f0f3c70a93fb246a32d420a8e628a1f04c436d807a8a1b076c81a45078a0e38540db8557034a14342c5858f1cc6399c1e985d727aa0f146398e4b1b3e03dc72b8e2b043e037426289b68a1b141c70a850f079e392c3278c73006a14340f787230dc201e406e8d9e8c9f141c327450f8a0e38541e9850f18e5141e28385550ab21a2492d8e4b1c76175c1fd8e628d1315542ac83f124b638ea327c3d31c29143e10f8d9e8a0f32d42838e3b07fa38541fb83cf1c9514362ab855900b601746af4507a46a398c20784151c960f3c70a445f8b1e1bdca9f442b81fe12342f0845e8407080c7ea84891fa5080e250848b22fd066602880ae832702140c8c1910ada15ac1018232832307bc0c8871b0ae61ce411941918fb607ba0a0c2ff051e18a431f86b10c1205043f4863682831d5c3b0819280c3193c0308439028206640c881ab8fd6158c0ce850f032f17b4254861a832310e432781990fd6018495381ab0d1e15440cb81910d16153c29a842b17c61a24571442b80c2050432781990a6a0eb400981ab087210ac91487af0d2a1a4c2bd85ed07d62d4a215c14100c2193c0cc8535075a012c00b8013274e145430084390fd60e7c95381ab0bfa1a3c2a8819703221a2c0ce81d30856141c3258cfb0a2617b49ee442b9452261c53b871d151d06660308141035615442a6842b095e4e9c1d686010096066433a850715110666030842b08721a2c0c881970a9a154434781ab0c9e4a9c5f285fd0a19050621c864f254e06ac03085fd0d1e15442a6819703221a2c0a08be508560664286cc0d0f9e4b4a0ccc1ab00c219d40cc925b0a191f3e57281d31402145438ec35d0997029c104442b887237d432741418872193c3f592a7035601843478551032e0644345854f028217ac2f6842b17c62b8c344853509951a266038bf90bfa1c72215c0610bd217b432794b909a5050621c864f0fd64a9c0d580610bfa1a3c2a8819703221a2c2a78141085624ec4a4888310aa24842318689126d10ae21c80610c9e05041d287af033a1fac3e78535085624fa3f5c6bf0a6e15823e7c61b00c11c763448a8682831ebc0ce81410e3a143e28786930ac1050629b81408f5f48a42b1866f0e3b14d430d464f835601842a8854b15ce193c2e58a8a8c9f15442a6854b1812153c60185fd032e064434584631d462f2c545864f0c3252ac5d78c11181e069c090835f26e242743f88515255d193e2a585510a9e300c2a68c0908c63a8c5e585fd0d1e1a2c60793710fd21fac3ab87dd28da0a34327817718162f62327c9431282192c289850f252e145429c834918222f641ab86608b9715442a585ca8a1b14345048e1882eb05d4617460d808a3412305cbd117f9172e60784e917f914362078407193d141e575846d081e2842236c15918ed10ae325871d0a210e1e0908a8a8413312433041ab8356182c21581ab00c2082435e861a8413153c2a5846d12b625741c3842b035610e41048b85252908262a7846d0a96256c4ae8387085606ac34b869300c210e42528b85041111b636181aa870f06ac2a6854f0a9610e41c3846b18450e1e23681ab0d7e0e1a236c60b0355) (ReplayFast.packedGroup 6 0x301e2728c069817291c5b084e91699301e52084eb169d2f969a894cf17c930161c4832897f3045c7514beb87f646825f2c79304f12f8e1b5826097c302bc1304bdb8bda11d25ecd3510f252f5e1af8bd697a32acc55a84eb14452f3e754955a979b18bc1924bcba00212447fe4bc3892e125481149f197860a0413f89f097872de414289c69723151c2a18b8589fa12f25a9c43d17cd2c861d0948c95eb068413e4aeb887a2d1a56ccceb15a33c74204906a959f09840478258958716f412c4abb890236da54fc32d1a4a08d254cc59127cd2a5ea33921104f6342c7d14a958b8e0f02548c0c30b8e11343974a8f8386146c2ae4a71a0da04ba534c62f28f5297688682b71f8d07a60f49082945713f4a8745758776111cadf4503847a19441a441fd83fa3e8a212c575082a103c8b1840322c228a42124039890200e2212c575082a43ac8828575082a103c8b183c922be0f54769805d0062035c212807900ee087c0ac905925563f32212c575082a103c8b183d51da60f248af805d145642dc04281dd073200c421280031b66105c8b3840322c21b6439c86c90a0651046ad80fb04c60cac944806b00ce06e428281789457035c018874c884b1054207857522c6100c8b0910507aa0f24769915f0062035c02e8a2921d6109485b874d84321d3449f4425882a15d42019161081e458c51481a10b660274515801300364a2490d87a7084928ae20a8575080645842079163145216cc04e8a2b2556096a515c575082a100c8b0841722ce103c8b1910507aa3b4c06b8a2921d602140ee83c922be0e6402e80310abe3f340ac80770db21ce4364944101f6459413184fd140250e410585430a7e15ec9aa94fe945311143c94a1184364eba500c4a51401282650292888a07100c20a857522c2006c04d928921d6098ca2043ed8b56140c1f64a05987e09ec1f44649a4461e32213c01b07d1025604a842707d11096212825a8aef083c1058067243515d62ba840f082e0f3c8bb92d71fa115d62078575079e28222bac64908f2103c51584a31422281401cc15901fe0e7401c805d098a28a42bb857507721e4437f86e3001e04b404f80769453056407f803900ba131422e8a5d0f5528261e2916c8feb0e7402e84c5001e1eac22e4649a79628ac5148a09253e103c32483cf20ba45d42c5815901fe1fd4687917b2926456252ec6ff0dc604b405380768c9328ac324840f08062972515c40f082e28aa514c649081e100c20b8481145228ac52ec703079e45ca515c3cf22ed28a62078a11879e45d2324c40f0806105c2bd83ad0026192424083cf22ee45cca1c91748c930eb4009857b1412103c201841702b20f3c8bb9173078a50e41f5916d22ea19242628a909413103c502c3d3079e3b52500c5ed0e0713f423a417b85720b2c1678fca82c3058415b82c922b905867fa82b11fa9037e05a85510ee21dd438186f3033605840bd80de8e230514388946c930f14cc11481890b661c149a38258831305a41ab818892b7148469a4951aa46342a024c013008a0124839493f84ca510249dcac315ae2b7c568493789fa354242cc65706d51ff6122822c8fef02749bc433182d20cc23f4c4c1287212f23edc3291a151f3e25783ac8f930c1c62382191a211ebe35a816b0a4233d23a7c51707b613ea37bc32905e513ee2ae933909f5132e1fd874e82a32a540a0c1411312132c0a88a970d8216f49628a930dee10e421f922f15091bde51584cb02a22a5c36092c5152614a435b9337034a06845208141131206fc1ba885910b615743e486f10f5e294426f86f715211ebe5158141131206fc14080b30e67029c07046f78b92486c11d86432b7505460a88a5c85cb1b141c641518cae132c5208a2b028226240df831529620d7c311918d064a1bdc549852b0e664dbc538862f02a20b949aa8731150a0ebc52880b5087e170c21046f7a58a132e515836906c62a5c538948502d218fc1a586b1145605044c481bf0dee132a399c6db14d228ac0a089890ab61c1c9b7843f0c5e05441728a848e33110439945bf86d2563a103c4410e0d05060a08a9525822a5c35886f70d8a4d2ca2b834b06c60bdc52e9485064a29c431f92f50ffa1fb431b86250c4e42045484141952a4b0454b86b10dee1c6411581d114560dd442c885b018209eca2a921b0e622974a428a850b7e1aa4538835f0aa205043fb8a690c4e081c5488ea326aa044497d925f0796498239fc2bb20a51cee739825a8e3b1b14a2b4719a6960d2c9608a970dee28ac1b18a7114ba55ec54a46f78a6628aa36dc35502811a3e10982151d811a2e75590a48c9f46c4aa345a58af60a94a59439ba8fa2c8a180c3011f223dec2038f8c866710342058f7882370ccc08d908886670fdc204907886030c04204841524010c068f7840f23c50b4613f8300852b0a547a98f5907e23d5a14ac29523260fdc8c8429588120cca148c4070c9d07a60f48f9d22d60adc8004287850e136c2748a9e850f306c2718a9683fb3a8c90841fba6aa519c65e41eb86f61b0c2e486ac83270c441ad860905a106460ed805b02ae4e1a001c30706ee0dec6c881931af21a2c0fd8c9d0e2e36bc0f58c5b043207f46c8830703d6316c10c81911c2e064c6bc859d0d160ddc1ba8d1f04b2162c001836b0403195c2da41eb83d636440c9868b06ee))) (q (q (ReplayFast.packedGroup 6 0x2f44298922850f0dbc07289350b7a24e20a0c141124503960728880828311140a04229887210fc491814187420e8c1f140e581ca05041d283a301ca02f4491828725fa242c01088bb017614cc0df80a7087a343c38586f101c20a0445140e581ca16cc29983a107460e9449785310d66070c7478827014e1104114855d12161f1497e928d18e503961d080e5085e3a3c298c92f03861acc299802111760e8c1d28923298a15743e187c50f324a343ee9309267e24ac97e890b0312100c623442f81ca24bc0e186b30a66195c013839f00320e8c1d28827015e110408a855d0a861f1497e928d1a1e242a1d8c44729c50a1e4958533004222ec1ed826b0f761e74984843d02834ab441340e5804e0e7c00c83a3089e49e495680ae817b0e841d185c7089210ba010c021017a050446e802109f20a1c0728020850f008405e8141121624d44408c3b125e53143834141a696006401581370b021cc41528141000e224c4348121000e160430e839f00321e9c0f493110b0218741d2947f2aaa25520a0c34b003200ac09b8719102e050444284e9108d0506a3f85810c3a1cc40a0891109d221420a0c58100561cc41528141050e1954436428782d206f40908fd5051e23f4483863f0d6218420a0c58100561cc41528c3b04c600641d083a516e61e9c0a08287037a05a431f86b10c22138c4a64141873e07a41d08f9f0b0215f41ca83a3074a21b442b814110ba14c4094820321320ec45e4901d2022179c2c887f2902f160430e8019005604dc98847198b02187400c802b026e1cc443a88f311b2213431f86b102d24c440de88f328fe251447141c58a6e135a05ec8ef08a600860e2802101790a9e0bd816080430b4c010820f20be06841929448817b02f4153471385ce083a153c847112621e41d083a516e6138c44340bd838a02f438c85150b0200ac00c81bf102e1cc441582a7054a04dc389887d11aa23dc1aa812102d218fc0c3870d0ffe4bd4481487d8b020e841d28b732606187443e8073115a138c452487d80321e9c01581370b020a940c788e709c6001a389c581003223cc98188b10f4e1874ac042a790561cc438c8c3b0056160416982a70e26252c48f855110f91c4e0df851507460e94445890f11b2154405a835f02421c4c0b1816b122a144c31c8897014e062a44bc70d0ffe4bd448d4713828a0dc43899360911705141b881bf0a2a05a41ab951511c2154405a86d50e0a4e0a415c7310e321454981885102d221b41ab863f037e16040158019054a04dc42687a710d218743588609031e082406b8a5d20a5208e2a88856903b239c3838912902f0714013801906d216f43d38be08e331c643b388388e3300841d083a5102e1c644228369266e068482f820f16e620cc26f883c8e331c6439888230e0e207238ccc3b105502f60e280bd03aa20e440984e729e620ba32ac6db109d02f60e28027003202bc49c85bd0179135e1d183a51a5502f62d98c3b0e6217243b3888b0caa0d2c12580bd0726225c0d4935309ad195636285c90e620dec2c080210afa4cdc172819d034206949a9905f0caa561a05ec1bf1876222c05e891f1232476438c891502c64d4a445c441087a250a05ecc3b1116250c4a5863f0179222e0b480a7037e0e8c38c89750a66343c31f8f810e0a0f6c3b0896924da4d4a38cc7190d6e1acc4bb487d91e60a3c44b802b003221b409b814502420bf4a568fb886cb1b041b294a9250d135e448887510fa222c0e68c10838b172461d8923126224bc0e2890b074a0e8c97e892b07b6209c21e8d0506de113c7bf436f804e006405741c5926224bc4138c3b124610f40e284d7126907160e288271876248c0138019074618fc44080af037e029c29983571a1e3e0438283db0ec249b49a9892a838b24c449788271876248c4298935038a0dba429c827087a135e2278c4886df14541b78c3b124602d42a883a107460e9431f888102d20d5c68787050ec21ed436a816d028624ac93685130d3a135c493814710a524c64138c3b124610f41d183a5039a327428a8cdf12564bf44858931126a1acc2ae87c5251a2204687c0a7031124c61d283a319be24ac97e890b193a14544138c3b124610f429c8881124a029c0b489310d6e497409188529a0b029c4404cdf9876248c64e8515104e073421e80b51a0a157466f87c29a0b1adc4984cdf9876248c1ed87990f6a107c3468cb58fce220264ecc3b1246009c00c8c9d015e0e7c1d185d702293276413843d004e006444080af28ed18460948611290531ce49588dd06be50a262dc4d1124d3126413802700320e8ca358881015e24ac053952a988f0d5c9c641c5838a214a61dc5cf07420e8c066843698731b0ca8c4939873e0e8c08a468587420e8c05980b50d09230627589548d0b24e434288c0986f1b141944c2fa8a63caa616c38b06512e9e1ae893a95af24ec56b8ba6985330a41658160985330a47d382b51f2d30a615982cd20c12f7e5ef8546984f070c28d931e984b0d449c64c1d882a0ff471e40bd8a56070c05e403b80763c9401e9078807700ec0218f70867b16b419e824083d33e740f4489991422064141889898372c544d5828315fd306658684eb1469305e5b28b6309d6292a57acaf5242930562c893ea98272b7c9c04c1186aa4762607d47512f53036751949b0fb5) (ReplayFast.packedGroup 6 0x9e010802b073e00641d294f1060a00841cf83a5004e21a426d80b710b5009e010839f074a009c05bc4d70971009e26e86f0804302dc01080e503be0b72010d49d0d3a0e8c1d283a109a2069c28981630a86071401380210032114c05741c5a93a1a8c34a827482c70084a4e8695004e00640e240e582c60394114836902c6039411486c10042009c00c92bd015d08a60108027003202bc4b2836f12ba221c1d183a5045224f42a1843b25fa20721b7c16301ca008401380190d8e071631d80ae82c707140b1895c838b221c2be858110ba071c010809d0a2a1aec0c688e682c7239c010809d0a2a258435c831102c60714443951d12b1058e4b08021013a14544b2888706b6182418886b907460e940e094d308e6058c0b586390a26256216dc4e7098d008601080190f4d008616d8021016e0b7643284e312e10b6e01081df89c2137c43440bd84c2096c1b18240816f0e7c1d092ad089e4c0c1eb403b9182254a010c3a105ba0e94268819f25a602f416e836f0742527435183a3074a13440d78437034e1a74289841d06e2050c28a8395073e14fc23c8531037a077c4b8896b128e10ec1ed803b016e1eec3da879d0f864cfc2ae88cd0d7600820efc143073e0e8c275896912860f6c01d81df087210f4a57883883bf05ac2a681bd06e20e5405b87b90f761efc3ad879d0e2a0b6c99f80b503ee23249918838816f05ac0ef87e709ee1a340828d09265a1eac05b80b9001d14c60ef8395073e0e8c432886910c2215c41186b7038605ac21d83db151e00ec3e187b50daa13dc05b80b9020a1b3c684436f8d0a0dba263c4e510d10dbe423889309d6224216ec2dd060b25342c0857d10ba13a44b042dd8b0215f416e830512c2131c4b286b10696145429a888712b218f40b592ad106606fc05382090c12239a182c39f074a19e439842dd860a0b744b24305910e02f4146865712c216041cf83a311ce18741af86091e3e47041fe91ca85bb25842c0857d0a76131a16cc35d26c223ac9b540bd85b202f444380bd108e138c44940bd85ba0c1405e42dd8a620dbc05e84e309b60b7439e80a710b614ec436881306ba18ec36380e485bb0d641af802101ca4a9c21c84510886216c28a853b0a6a2344422894b12da06fc0b582dc8a630dbc05e84df09c6219205ec36f05b214c42c0857d017a131e4ae84eb10b902f62c0857d017a259429d894d09d2217205ec0bd255a20ca05ec4c7017a24f4227952886df0b641b78960898f0d7c473436f86de21a426e895486df0c1426385310a760dbc32a43058a620c1438886108e9f230442d473d873e0e9439e84c51e5233ac7ba473d873e0e847b78ceb1e451cc626b84bc8e230ff41cf83a1074a46ec26291b4898f25c416c84c68c230e841d28f63098a3da20c2c0a70309131e4b084e110d10dbe1ae835911e50c161d083a3074a470c26291c485bb0f6c1b993090b8602ec3cd932d0f6e131c27b42d98a6214541d083a3074a2dcca4e84d10c4a1a5434e86a30286069c0cf81af0a2610dc182841d05b21d743ab876d05ba21a44b58947112606f40b59341119a008494789770c2225c41ed843b06dd0b76342851505b91a161d083a529721342308c53b0c21195696280e484d70f6c135441d87420e94268819f16e6213c48184eb25a62402182c2f706090dbe3e5876b06dd0b7616e83a1074a13440d783a3293a1a8c21b81a70d3a144c5b984eb112224044b48943037a05ac1b8946d0a9a1c443ae80b501761dac41c88c902da3eb448c42dd87420e9426881af074652743518437034e1a7428981430c4a2dcc2618861109e21a442b884710ca10ec0e1816b0d6e0f6c2ae874f0f8e1f0c346875b0f3250cc16e9309083a0c24a39461187420e94268819f0c22195443484e525a6219232ac3a1074a13440d783a3293a1a8c21b81a70d3a144c34a802b003213a4273896b128e25c431d8139112620f409180a707b63c42308c3a1074a13440d383a3293a1a7428981af0d2a2dcc47e895510b6253c1b888c10a9a254c31d8885105e06f40b586850e2114c628a839f07420e8c1d2834b0c2214c432a8b73293a134434e81a709ae144c3988679097a23f44aa885b129e51b43ae870d110a05ac9b047318b020e7c1d2861d097a23f44aa885b129e255ca3f946d0c7a1ac433087dd0eb11956308865512aa184432a894d09c6216a38cc21504223afa385c21f04223ab20c3c1c102d6061a32ac58109ae1954988453189ae14c2343c221153114c634386110a611bc627189548d0f160432ac6790c39184623c802b073e00641d286110272490a308c4790b025012298d31111c5118619682970e7a49d21c7c54f0a9a1182182c38f060913665d38ad689af00ac00c8136885f12f41f1c67909710ec692383a8850f165ca9041418a2e4d12072c14101ca08a61d083a3076103961f1892b01ca24d414381a709ae14e44928229125e0e841d284d918b50f8e11494c5124624bc01088bb0a2e0f6c984879b0f321edc3e1888106df1f9c3438a8e845305040729305126905061148140850f0e8c1d291288453209c1f1892f04520734143851506de008445d842f12564c241ed879b0f321edc3e1855d0d0e32d2217c0e5126a16f4010802b004e15f41cf83a3074a4bf429c8241124a097412d8679286e490a1f1c0e5126a)) (q (ReplayFast.packedGroup 6 0x2b7a1c0c27b210d0d660b190252082086c74c42d98b061872137c21501023aea114d169084a3d2a0e9c029002e04da0cac6b912dd02260f2808903c22b0a0c5c1950a56062a0cac8890a32223a0c5c52112cd05ee31c863d0c7e53020b0cd13246220da06fc0611bd10226263808901be058449989092886131c45083d9027e07840f1817b050220945488921031640ac10f8eb1079a0f54863841b2195062e09f81e103ca0994108903a82f707840f28259098e22840f190a7208608542eb817b1d8505860b080df011204fc13f84c7288a07840f190a72086085476183d502f70f4c890912682c30224457889f2a4e027435a81e110de07044c340df8112131c06f816110fe131ca22818b004a15fc11481d3224a4e4c1f5416181120584263944482c3037c263887f01be225406f818b0d6a05ec3b787dd02c2149c447418b827e09fc437417b870a344c57e41618d6a037c04481e103ca0584661866282c318fc43d40df8112131c09f944501be0d640bd819502d2242444f891705b209fc29587750eda1dbc38687450fba0584346826f03f218ec47a41618d6a04fc0f381e103ca1b1c33085b30bfa097c04e818b023205820bdc4c70112511406f83590052078400b817b0eca1dd43ff82d9121224b431f937b0d6614ac330847111b60ae41c044718576236a16cc13f03c2079435a81c1243209fca938259113e22a404e85b326ed05ee38684c70112511406f835903c207940bd892d2a5e4de20bdc70d03ce07840f2847124321dbc3ee82d9122e14ac9bc942b013a046412f85b30cca17f40b0c8d702f6058482b42d98e1a0b64238c13f04fe549c3fb88a885b314cc16c4381826e3e6a1acd2ad04510b6690c876f0fba1ad40b481e103ca30943428cf481bf131c0449445123a037c0b484c7126622bc09f827f03c207941ac82d912e50d669568841115e04fc263893304fe1954761807310d50b6635d952f19e9037e0b4851505b2241406f852912e5037e263893301be252422481e703c6158c0cf82f50d2a158206fc1e703c629a44b181c1115e04fc13f837306b210e42b1819f03a60bb4420886b05ee1c04039814701bd0d6609f80bb0b860dcc0f381e3267e4cb43d081430eee0e0417642d9898e24cc457813f04fe078cab34089811222bc3458905112a04fc0fc84c7126609fc0f190a706b223c2044c4c705b2022443f835b10e50d7e9698542811304fc26381e505b21bc4345871103f205dc0f0835d06be24a429086c104ae05dc494813f03c602249d9847121b242bc140882515220f6c49044718a864ab4a7c408982ee0cac0f381e103c6079481990b92142438423890db0b3e022493a872b0e723ebc38d92d70e964352238c0190b0615fc238471191f20d7443b46f191420d7443742d9898e04fc38886f103f20b62388c1e703ca0d0c31c868b02ee04fc0f088f911fe227443b827f0382148438846f183c61a2c26382d90de20bec19090ba85b305dc45088a710de1ad40e082d88e231ebc34293248de321cc00c81e303ca079c1a081a906861a7c31c8177098e04fc2c1857f0d8214cc86686c71252150c23890c907b62484224872e8d8f09fc0e093248d8307840f28cc28d17079c0f181e506860d0434e946e8d0b16cc04e825e8cab007c00b808087030bdc1c04611813a184231dc1e703c629a42e7c5830afe218a2c0c707115d11560f181e50e6d059e05a8166886f417483582ad1f410c3e41480a711050b767968f1d042a39d209fc1e503c61cdc16e88b903c2079443881c1027e0c3c46786b506ba095c16c809d118a05dc4c388b6861f04fc21b42d983c2079412c82570b6602744ad413f85b200642e7830f118e115462286c310e2160c0f3802903c215fc00b85bd0a7619e429b922f117e04fc1d688b3118a11c423a88bd025207a41ed90110912402a187c58110e20b7445c86bb0c76233c29885bd116e535c4598169013a0c3ca69463b8cae0b622e7d4f90b9e0b62308c5b329ad0b66467887105ba22cc1b582d902ee23122e7c5bd29ad160643885150a5214cc46388cf188a15f62de94f929ad14c60f381e506ce425a0b0c1190576058216cc2dd117205ac29082d910910c3e16e88b9061e212226bc5290b410b7616e88cf08e70da421bc1e103ca2b0a16ec871116621240de8473116a0b7445b84372a29131e0f081e5269653e412b44739092079c0f18a691186138c46544378a2a14ac0ea88c685bb21c445982dd024221220b0c1e703c2058483b42dd83ce07941b19097068206740d481ad08e6233c16e887111660d7c21b447386ea005c91244378b0618747fa42dd90e222cc1af81e70052078400b8849026e04840bd8f9a82ef05dc16e441d883a11f42408fd8883b3f8424b9194874b173ca6743a3937626dc26f89b887430244976439580820e521cfc04101fe0e569cc83a886df4e04609830586ae2eb216ec1e703ca194c1a442db838206fc4124229a9f2549a0efcf3f225a105489f41c5900206a440341638d1e1a2a0a0d14b099644f2072d1f91f0a47742018f7a816f2ea48e491bf07f2474a01dc43b028100ae189831f000d009e1ab93208043170c3e9401980560e7c00c83a50042009c01d94f10e9d00ee16d802787420e9401384d1033e0084a4e86950aca00ac1cf801910ca25c427494f10075) (q (ReplayFast.packedGroup 6 0x1d4a05dc17711d202ec43940718052206a030c89b0053054c03085c700e2022400f8017088a176c040818902f60474014881901b209540b04029824e079c01481e1002e085409c4189803e005c0408061088a01c40f3802903c2078c0c48137237a037440c8811102a086410f81211f25054e03881e703c61a5436281c32ac6054a0e1c13f04c6177a0c4c07103ce00a40f08017026e063a071c13f03ce07840f180e30312099481490c5057242d20cac4172265062e1678fc88313079c0f081e521d240e415c90f682f7079c0f08165a20e451c15c904a82c3079c0f08f1b1e6e0ae47a341538646299c071412783ce07840f181268273414c81f82bb026e3e5208ec1e703c204e2071c1e703c2029688f904105724402038c0610b8e11140448583259a56d430e406180e2018405280e3023904e674c935b1d7d049e8519025057242ca071c439087a4a9c49040a580c204fc14180e3014a01c4014801729f210f41878855026e048478440e380c2038c038411d887a11044a040a580c2029403840e3887a220a070c1bf0a66343a05dc52101120d2c3a786111b99029621e88de80c3206c0308089014a0d8c41040a58176029440f40bb903204fc0f3801f03c2078c00b81f9051e428c81380810e15018640a82db104a038c40a80e110821ad409f8829017601c4030808906960dcc012857f07d610ec41b8811023a20b429a883504d605ac3dd87bf0f3a1c3c3bb8715294e054c1c1411da9f2145440a8841002e11e409183ad0a8a3e0c0bb85b30ac62082071c82900e210e421d8df5106d03864148071087203844168d61087620da070c82900e210e40448029004a15fc00b847907d60eb421d883728d62054a7c8139106a2044091852f1f060f6c33d900c814b079c0f18a6910622044271883a80ff3f1c7dc82b91f2901c6044813f03a601c4070807f122e0d8c298892d12e60a0c3b7407f827e02cc044834b039a038c08e807f08e60d8c46b890d123a170c295933108421f0c3e287450f324a3499f8165113e0a043848227013e0294406813f03ae017c369874124ea09b4140889e80ff07342a5813f016602241a58373101e248448485c302ee14c44948933070a05ac28d93310d6605ec03f91d8823b02241a5813f0506135a071c089069604fc43d87a102ee0d8c44a887f03160a0c2d0407f884201fc3e184fb184e166c3e8860f01c5038603881d3102a20dc070882081c7180c3cd83dd024e04742ca850c81c305dc41a851b02d602241a583630a622094420881b0d76073c03f82c7184d01c60e98089069604fc1b9858100e220544148837038605a43de85510176209468985a10eea1454295851b0a4a1e7c0cd8841106a20b499f93010992191c1ec92a9106101c62c08025002e05840ca84730cc202241a585b300e21bbc94687dd01c2225431f86b30a4e198a070c089069605a4a894071839a04fc05980e301c201c4053886e80e301c40f081e30311065619580890afa0daa0c4c5d7251505862c081d301120d2c4478189125a1bcc0ca81608de704fc0df80b30eea1bcc399418988e606244b9458183a604fc3b5828110de22a409f876b0502213c2398581177623c2427c13f0ed60a0c2be8bbb12651dae0e98025002e205441b87bd109e1dac420484f8656216404447bd88e6206c38388408edf02241a5813f03c2078c49689410d6a4bcc918809d0eea1db4379879f0e8a1ef499f822700e20f64454821525160f3c2eb8c2e8313029c0df813f01660384377928d0a6606220e9c025002e1dac0e945df8bbe226413f88248ed716f4330c0af29ad177e09f8263050222620e9c1d3109e206a1c2c13f0b86154443981bf11e202241a5837306d6236c195817705061ad490c88e90eea1db43b7863d0a4237343b5879f0e8a1f443ee86610b0e4a94980826d0b2a177c1c2484f90e623c4003884f0ece236a427c6b101120d2c09f80a725e5074e2c1861d03ce07840e9844f23792136162800680db4c74907886680d301b40344849a0ee0aec82b4847819600b227dc16b038613ea3dbc4ad1a9d1a4631e83b9076a164c20d86910f6e4a8a098c001001604c2422c04d107b042409b48398c8e19fa09ec5350aca067c06a410d80aa0434255813c850f5174143460d80664ee200cc0190c19192e00c864a87cb00641f24833803256da0bac01902e920be00c956c90570064ac648278032546a14dc0190535208e00c9270903b00648e3481780322eaa409c01924d1201e00c92f08fff00649b347f780324bea3f9c01924891f4e00c931a8f93006493746438032190a0a4c0190291053e00c814e805b00640164585803216123e3c793140a5574abe47b994be001a39fc73f207d1ebe67590a88f4314c443d479b83ce07840f182cf28bd1d9624b8cea8ebb100c20a90d084d7147413544d986fa13623abc34b18511d3e1ae87ae852310e4148468f84221a3a234c55708d11d2e04794e08e7b46dc3e447318d8a494a0f5c55303d51cbe0308cf08e570184703471180c231a2380c0611c911bc60308db88d8f018469846c180c232aa345c0611c991a160308e328ccb0184723465580c2394231dc0611c4918e600c8263027e4caa2cfc3712059158e1ab94808a330d4c69e44c7874e55120c6c1c7031911c62209478870b07749f1434d869a) (ReplayFast.packedGroup 6 0x143610f8c1488431aa40db81a51ce6090c621824f0a42486c6668c8319a203c4132821901ae26a217cd2ab1a3109a6376893e845f070c2838541045e09a498a92ab1a7211fc17c8c89027612c4691858d007a4fc426483131a510be695581c30a0e09d46a085550ab204ec2588d2307f6496c6964269a556351a117c1c30a0e150498a828d057208bc09d8479096238842c8804305f209a4924801d099238c4189d59728410be60e185070a8212c471085530aaa150c33d84151cd909d60e185070aa61554a0641db99ba076c13a92ab1a39076e2928cdc82af070c283842108de0c4c73986a9036e055c6288d9d073a0be46c385ef0a1a334415f803301fe16046c78c910a360bdc0d986a505e6353415081db00b6284419b86d90d1235b2286c0530966055217cc1570842070c28382ad055233442a08d8e82af1a640d282f724fe0c4c73981b703661a94298857d0b0203c42c182f102ae310c641856302be035c17c898082af06cc17b86a505e20c4c73982ad0a1a314c06b815713020be44c2458388420c4c35481b70b061e9c0088015251220049e04583834a06cc17b869924fe1a941798a668b0356ac189457d8a620c4c73982bf06fe56ac2b1cc43034a0bdc34c927f036e154c2ab8c8301e2035c4fb89f309c22612298c4210a4b070c28384b327c110860d281b305ee1a9421081f705e61a649d144218626108416382c12556148635481b71992337428dc2430f4e486c3c1442186261aa40db8d692556341c3d382bf002237dca0d92888627070c283842108de148417b81b30aae1a942ac83130a4a160429882bd0a3615046f682f3098a3e8c6f345318386141c210846f0626148429285810586155c2ac85631f4633e42628ce88a4b086c1098d39189613141e68d2886271484186831305ee1a642ab81a524fe29ea210c525084215f429845819a721314a0545318a4214c4625821b2816070c2838525262a34e418a83130aae4efa298c2c5044231f2290c5310a4a070c28385811a8e1484a0593151a7210842ab84c50c6a15f4625815f1539160629885250842070c2838521058a500c2398479096238842c8804307521e1437193db18fa15f6023940e88e7154c2ab806c884310842398dc68a63070c28382f703661a9429882f10afa046426b8679283915f617b86a5036614c4a5182f10bde16140e185070d4206b42be8cc50a822f049ff457d85ee1a940d9853105e217bc0e185070afa188423c84b3095e3054671457d8386141c33c92ef09ad14c60e1850705ee146c26b86790a623314155941d19a914c628d81c30a0e0bdc26b8679058614c22b1ccc905863432298c2ad283a3452292c5251a8e0b1c662452585860b14683452185ee1a940d981f705e60bdc34c81a52745146e17b81c30a0e48342a0937f1a2a0aa468e450d9b5a093c64a44e785764cca22fc0350442117a26bc4d709ce336415e8cdc89cf0b0c1648dca89af346466282bf1a3913262ab8559078111ce1628d1488430abc1558d4687cf131416d93c51a110f66130825b047a0daa1c2c047026d09d613a8df70562371a1a8cce9056e36d2197c04114e10c3e6268c6f05b71314913427585720b2c6d641cf8aaa155c0e6923b039e33e2137c5e10bc634e49d58d1484db4f0c6ea426b9b7613146da426999820ae464a422f9cbe0ae46dd41cf9cbe0b3c69c41cd839a341c66282b919a90736a128dc7056e351a0e5c6e10c19070e0e685590aaa070c1f381cb045e073c7018e41080a175c71a422f9b2e1aa40db86990aa6155c0d283d318ce0f3c2ed8e3501ee094c06e8d2d043e0e8a0e5c1cb1952175c2068e34839b15642aa81c307ce08bc1fc83ff039a0f3c70d422f8bae0fe420083f30aa6155c7048cad1b360f4c1298c6b1a66087c5e741c38af615fc41581c283af017403841d39c1e4eac6d941c3838607341e781cf1c820fe470d41cf88220ffc70141cd839a102c1ff8e34839b39041f98e4e8397072c65d84011c81072e20b83ff1951070e2aa855924b6070c0e5840b082e0f3c65641cb838632ec20683cf1c9d070e0e18e1b082e32820e1c411082632ea061c0c3088e4ad20c6c6bd04e9062674d8a2506a2289a0bdc0130e9105de0228aca82c31ad429980a70319054e0a98a5109d62e2a0a9c4e509ce295a0a1cc0b180e2d3c2738a4882730dd436285f0824f0a0c1428b0a823b519c9aa40e181c204060808a8d09be2a1a080c4e127f103866019557151501c6262815901fe13bc3d686cb0f464f1a030c5e30b0e196c2ce86170fc21ce407c8a9e805303fc245845c802f00a40f381e3002e234c53488e5000e138c4254017805201c4044801710e60d8c46b857d11e2018405dc70501c101860148089002e0d8c46b806103c604fc038828103f2352c4398169037e02cc1b986d5028a212a00bc0290afa23c4030813f00e20a04044834b03c6236c0e586b524621dd43b680bb11ae005c169832105a1005e014857d11e2018409f8071050202cc1b981e7003e078c00b88d314d223942a78101023a09a49c8862505ea050c0cd808110960cbc0398ebe823b018409f80710502007c0f081e5002e09bc81b410183c6079c4698a6911ca153c3a288f1101604fc05983730b06075c0f2909f21461fe4117832f0b821b5408080070c3a42cc2f194270c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44ca290c44d245d0a9e15388491f35141e419937289f70cdc10644f180d6019c0dc4117822e17e45cd44e78b22507a272c58d247d135e15d944c893712843e092cb2875121625992068907135c241901d09363fea241c483090a400226bd01b204103360668dc289930b3caaf447384e6537209cc13902be05647cc41399d3a056c741400f801e04e2034c00f00d111be0078aca82ef003c0bb4427801e5622210c00f2afd0fbe007885e87bb003ca6643b9801e17c21cec00f2af10d46007920a861f003ca1a42f9801e17ca14bc00f10250446007811084df003c5b8426d801e2ec2117c00f0ff50826007923883b7003c93341d3801e1ab20dcc00f0371073e0b4863f0411073613f828113e5070e0079224836f179c14b41b389ca136c5dc41ad976a137c5d941a582b2040a0aec21f1631055e01a821514c1040e2c684e680bf1b8c30640298af60fba007c00f0aa6155c3dc400f801e3b4401481a5001e1aa40db824304a2093c90d87a700224a246b18d57082a322a014c5550aae06cc0148d872476003c955822f0aa6017c137402983ee06dc354827d001e040c768800f255608640d2834b08420564014800f255608bc0d281b30486290451a84bd04ca4eac6b8410380be003c739800f255608bc0d981c30a0e154c2ab855518a648eca6d405f9da2003a014c00f255608bc0d985570aaa00a46e3923b261900a60d2834b001e4aac21081b3091a12840e9400f835a08bc007802900be34a42a985570205017e014800f035a08bc2a9855700be040e1e2826e80bf08bc67482cf1c6100a600793f100521324694402980be003c9f881db001e070c283813b096211e49f88157036613246da8dfd1742040c6ac400f80be06b411781570366070c2838029001e36ec0e78c6f02764fc425884791c1e2e846ae8103842a3052007c00f05b606b402f80290206055c0d981c30a0e057409d93f1096236cc5d08d5682bb003c16d81ad00be00a408184c5045e055c0e6830f079e0be4136841b076a016402e815c84db055c2aa855904da0b3c6648cef084e2e82136c22f0aaa156413684271c890c3e1178e21059e338a17cc2f919e5040e11785530aae0e9c081826f897a01b2081c47d00864dd43bd87a305b613140ab81b302324fc413685e108ba03ec924810318a605765d0830e8207131423e804326ea1dec3d185e108ba002c1da810308b21e043d887d50f0a1b8c16d8591034a0d2c0ab81b30aa6155c137815d06a22e8461a839d0c1213ac194836918550e761dc85950b26070c2a4839c86a30ee42ca8593038615246198c8b06a20e7627686130c7a1acc3e8869126790d460d281c30a0e154c2ab860909d630ac33d84151ac509be26285530aae2a6c516807709e210fc3198c2684db08bc0ab81b31b8e2e846b4400f8052017c365877b001e04ec13684790525003e3c687b10da21e4437186ff098a00a40ec839900be08bc0e185530aae15640e6826f1a0e31f407f848102b200cc096805d001e117422d8a9b150e01dc27883dd0bca10fc35b84fa84df1e3436884c5034a055c35481b7059e163c2f0847f1886117407d826f19920b7c14f9419041509be01a87910e4a09aa136c7910e4a08bc0ab81b30386141c09d93f10962388462f8db30b1e00d45d08d5704d708540f74029835a08bc0e185071a8e09bc69c84c508fe00a4691826b0f1a1b4422e80ff25ae3312135c1ad1a7206cc68a81a502ae1aa40db82db1a1a0b7c5d0820b003a524490d402980be312c0d68d39098a06cc68a822f1a8e09bc0ab944b0ef61b2c3d182db0052343466293f11741076e2648c62826f00d40ed937480bf09ac1a8822f02ae04dc0e681cf1a0e331423f83cd04da33a4664805f0b2e0f4c671804328b64dd209bc1ad045e06cc0e18507008e04ec09b940f08f212c407d8dc71a2a36ec6d985e10b1e3392135c1ad03660e74023940f079a09aa1cec351045e073c26283cd19d10d460d6822f02320f4c25e847285f308bc72982cf1a65076e94e81da845f08bc0d2427588fa3052136c0651741076e01a805b042a01ea0d6c1c30a0e115c2379315039d069634c81a5242a0ca40abc157035a37840ed8dcb05960b3417c41db84ea09b40ed825b02ae076c68c81b31b5206b46f082cf249e3362136c15727863754124824b1932100c6ef41db8486055c7398c57036636a498b8cd9006615542ab923b1bb203fc1278c99073a1aa40db8d7504a2377c6c5921b03b6354c134c7830f4d076e04281dd00b609a20d6c157036636a40e185070d42154c2ab81ad03b6507403686750cf212bc6ef84d71ba20d441fd826d068d0d469ce93c083b7055c0d98da90386141c25992168367055c0d982b30562076c17cc2f919b1076e1a581da8367055c0d98dcb03b71a640d293f28367076c15b82bb051a055c0e1850703661a941a882f11bc234642378dd9090214846a9820f00221e9a290c1570386141c2378dd90a420f9c6e9452182ae093c64c83c51ba20f242048dd686a30d440ed451ba53a18321a8c28d0d5206dc1a882430f4e486c00881b30d4a4b24192435182320a3411781cc862726344c584df131d08be0e185070cf2154c2aa854283b70a340e1850703b608bc21081cd198a11bca498cf908f212bc671851b0086164414683cd06260d4228dcc4319a2) (ReplayFast.packedGroup 6 0xf4c2b18583080e430c8378211223901f6192871d25ba0c94071887904aa0934129820b015a02ac04485d50bae20ac03e86a5073a0be47a4873280fb022438e80d1051201f438a886e8aeb15d45e74879864a1c7496e83250bae038c129820b04aa02242dc80ad01561a3c1e68e8f27be141e747868f07a6160c2b1850701c20fc425f90bf0422445210dc3070436085c62746a1860e362410c8c548a4b1a8429282652182430c20390bc81c7038c99d40f584762e72071c0e310f203d4448c3250e3a4b7207ac5b901c602242eb80f50ba252bc2ea8325079a3a3c1e992c31056224c1ce82f91ce63d2444840e3864a1c7496e80e284270c1c10982171a21024ea5780930bb522566d08415191d20e641c830681c7038c354c32508a614c61e994c88237046c10e853081c7175ca2380f5295e0f4c12582510baa17442dc92c3064a1c741e692dd1d1e224c448876f06d6038c3ff884b0d51224e2eb82950f9a33ec104802510662f3a448c5831122212c0128cfb052922469078ad88b07160c888488b81c6226a144d0ef2176443c14483cd230d222626a8bce910f3b7420a8ee2910b445c88884091e71220e420919690ff14bc2998c208383070443f4881964e2d8c58f8b610db62cd20e0c87d251e07042998bb690ff09fc5ca487d957e09fc55940218c7e008243dc6b10c1218da43cce7304c10a7611e829d06890c161828b9e869b0d345eb45ad8af616b431881d290ef053c26948038fa6200a43ac8731cf60fec7404873882a0ff477b4097812e0902438c7dd1d9642bc10a904e8407480c10191e5090521be26c94ec90b3151c27f84bc8f372164971879a85130994144486d863a5222406c3790d7a20342ed4129823204a2347c16320823a7410c90288d031af4340416382c61a3c10f821d1d5d20e66c482111a2d160e83282112179026604c83e88ac7160c2b1883890d7196c77f486987ea3baa3eec7dd1d6e0844752433b86760fba433d05b0c061352432c39d0c3d00860b4802090c7473c7b3841523711e8634e87a090c3101c2078f6090bf0c1c62c82151a352176a5287d290b729a4a338b72823b04745344859a3be4b8c7bb432185320c8242bc41b2249145e28b852915612146293885090930de40a4802d0372044c17a411b823621247904855881a0fcc2028f7090a72d6c28f8ab28c370e7430d48518a662aca427cb13162e2c7c57f803b1639212e2108584861b00ac425830d062a2a02425c84b000d119e0a5846690970c7c18d8a5a9093046caa6484192be469c2048f5c9077172495f4839a09642b41099116906f48dc76248359446292c51e874f148920c601a937c905f28fc5a4831d167105ce0e88172905b0fac93c482986f2161431682f92965209623f87f49043493453f481fa99654ea40dc81b1ec9206640c91d49037100c7b64819a37e3fcc081915a902b20e42a34311946e28f41888a4890272c8c525831716c920460c48a32901f1af433f480d8b6e190c3a445318a6210241f88f3e8cc7056c0af8e868be7198c2f982c520311bb631682f08dab1bb436a427d835e23b413e480b835e0e4a401c5b10b091fee2e7862c8ff32f3c0a1846788ce13423eec21f043240c23e2c8030a851f0e03e92e68f8329545c68b928f7b1fbc19447bb8d6640823d6c39d077212f238ad2d900591a9e5fc8d0a83b70ddc0e981db0e2906c635381b109a91e862d888328f3f19341a4479da44248123c1c69d0f051e6e1f88f808f0716c431646538ca6426a3b7c39d0c391dae09094b681e3068c0da80f08ce719ac339475381de03a40dc47498c5a074a033c067041d19b600d866c8e8341c482a82bb1f311ab683786ad1fc91cfe131813f06f6074c13e862d041d1cce51b9463163d12fe8359067083641a224ec49d0905080e24184a1240507a625f89d9141607a483e8483056e080a38ac64d0b091c3e25b806c8cdb0044336470997de138c5f946f389d62832376d2e902b639ba339c67303a51b569748e748da7539c80746b59e1e3c541fd8f108d67125c24c849323d918b63168584862736f418945ab8b56074a356c2b722a91aa60e9834905f218c233ec15f0cf91a960d181b501ed1a8687990f107e243d234cc79324f11a263448f668d23022435e86430cfd1a2606d80d71dcd19f60ad8e8c8cf754dc76d466d803a20ba02fc49702b250f41ca87850016017a331c5f31f41198625082cf1531197e8c682cf1fad0a7614e85848ab315648e8463d8cda0e7230bc0890c2d18ce1ce858484db022436285d104d9188616390768c2f1ffc1a3426d84da16122e0c10b005904a62e0873e824b185c092897f025225e2092c123024a265a30bc98913aa04844cf46138c8619f2308c2c3058e414a307c60305e503d60d181b501e91816325850a8c071a5435185da8be70b0c16390948be3197c32e92008bcb0a041428b6a8bbf273413f89f68b830b3c52e45a18b1e00fc959459b8b363f842518fe28b3712c425591ac8b2b162c2c790228b27053c2684583a0d6445c10890c08b0320742ed457d85062c222b1c217043a40ba2acc2cf1fd9155e17c82a28aab424c848865f20e9154e32585108a930a041428b7a85a329fc5358a4705a229522a0c54105860aac7e845419fbe0adc8a945319e7a44bc1fb912c8a4b2e94a99913f07e2)) (q (ReplayFast.packedGroup 6 0xde42ea85d1041220a4336882b0bd617d404080470f5a490c0b9c30d104105be0248021269e020402385c70b72005c2ea83cd1056370c0d081af036a4b4c42581498f5a01b208dc2c905963f9a080c101080e2faa080d1a307e246a207ac16f053901267398048815b123c05640eb8d662f2a073c1d10d4902fe0108017100502b624a87ba812f13641b7893a8093025c19280e70fde171405f802105ca0d8c02480810036090405640e78042011404b92dd064e14c2070cbcf06260a1414080f4812f02fc95f86030042005c07086c50fde1f4ca7b809704b6011602293b10101025e2e283790042025c99b8261033a1d2c14c93d0812f0d8c1c48049012e11ba070c0bf0652038203ec9f100f903861bc92bf07a6180c01082ef05e6069c0cf817704b621e49e69278817f0f4c1e680210b9203343368081008a096c11d958324f102b69d8825a80fb01f459d40ab8be64e2a03ec9b505062c1a010d2ad00410196325820880c70a5408d8562807706f43b5402188a601f405f80ad0156039c04481492696018c04e803b06f2298c07585bd0b72094c126862d0dda2e741a082f505ee0474a338bcf1d1e33ec07082090c9615442a1810100422e8c032912310ae449a075c0bf01ce4d2c03e80ad015603aa080c10115f204d2073c0bf015602b401d807d04aa09245ce811d0b9e114c0a4860302e6039a075c03b0c0603aa0b9c2f502e60ca2113c411228500865fa8bf30d62008209ad1431df6087c84840eb8652039e17894a3029103063fb874480c702fc05580ad007601f4031808926960524060807d017e02b40558063011205249a580ed0076180c09a40c18b720302031c0bf01ce03b407580ab015a00ec03e82550492180c5ce8063257e29a42e7884883ef1bb40f182ec81eb293c5c68b7e8043536453f8bef16fa2fcc5e98be715b62fd4313814706e60082064c0c323e63e241fe91de818721543cd40c186521bb205fd33b08a602fc2dc94af007601f406092bf14d21fec17a40c1817e17542e883cd0b7216f4a5783d300fa0de4064938f01821cfc2c285eb0bea192c21085430e1d02fe03e94af0076180c17a883b0f7a0bc2049c25b10f20902037c487093a47a201dc5b500fa00ec2268e8f0b8e180c3f78093017e519c27c803b1d1e01f42e385b5089a180c3f78093017e519c07a806f0536030a0e0c1c11e8a20147a041c1838244bc20a91448383103c2049132818700ec22685b50b8e1fbc0c6873b01e502fe179819f0185024e16f82e10ded019613f81c110fa05a45bb403b80fa16d404980bf00ca1c7405581e7015a0524a0784530c061e9c17981f7007613e414c94670fa616142ed823d0d5e09641a5871526aa0c3407082270876445c239cee1043e41aa0e8c575080a102c8cc403b80fa024c05581e7015a052405f85b508a6180c17987a700ca298cab2940f041a07f401d82590f2611cc289818d0a8650741eb84bb075900ee05f807d012602ac0f380ad029216d4229860305e608340fe895103ee1e9c0328a632aca503c38e834b04920dac5ce880d299e144c5e780e1061a12fc292830d0f82089c0e887090075074613f86b925be2a8a032c0ab03ce02b40a4837901da019430740bf88a60ca40e880930f8601f42da80f70fde02fc2e2829a8f8701f416f82e30156079c05680eb01da039c3e188489107006c944487984b60cdc130409388a6024c38e85b500fa52bc079860305e620ec95f818d09f21cea410cb4f16760c74520473b9ce62f8a049c5b500fa0b7c99183290d8a074495e836308a603cc049873a822717442ea882880cb079c07580e700ca044c0dc41018876040218cc31b06322a323fbc82106320c7c5f94745967e2d8418e8a468d532b448324387982a464a113d4d90f8223ec1c1876d0e8a09fc1138fbb175e0e1c57345b580fa079c1bc85d10baa0be44154583849216c2089c1130fed154e28984a30aa500ee53e8a6f14fe293c01d8a76885f0d9c106842e8aff49042da4575a352464c20891a68a432104441840d1ea5141e1dc84d28513090ca68413f90fe2bec2968aec80fb0c9438e92dd00fa04fc22988ee827f082c283828900fa0c9405680ab0b7a1af429084530c0650bc3d3868f0e2a2f3c0a181e51116134c254813e8a0f0c9414480ed00fa16f435e852107a6141c0f2813e8a0f0c9414480ab01da01f40c685bd1ce61af429094cf0b8a180c1e680ad26e6141c5e74289a67601f42de86a880fb0c9438e92dd08a601f2071c28920c501f603e9323258613e40718b9d049a180c2e480f524223a3cac18249048a525405680ab064a1c7443c937301c212fc1448ba30a4b10ec770821f222d0a26887821f1db501f6192871d25ba0a2403e85d10ba6171c351820b01c602b4055857f0492160a144c07d0ba215d203ec89108a60a24292807d10f10d1e8c59189080e461214ec089053a0d1a43cc60301c602b4055857f811215fca178715979e050c9b984d3077e51a22bfc3cd26e62f3a144c0e300fa0a222bac0e3051302b43d382888a4b114c2ba413f8afe04fc91685248aeb01f4071824f0512092410585750b07180c07180ad01560c9460b8583285e1c541e288888e2b2f3c5ef88510d4b46cc8cb8407234d160e1e983cd179e050c9b98aef027e496c29242898416038c192868f01da) (ReplayFast.packedGroup 6 0x160c0d9823b0aee0e4c0d481af018a0b443d38015005e013c8ab8ee50b6a187432b908b0afe3b7406b8f5285a3069c3d684790042096c05782590042005c2c28599002a00bc16881db25f10b4634e82eb0692158c356836b0cae0b442bfc5890afe0ea20d9c7b90bb2174c010820b251206cc07082eb00221e9c2b145838042005c2c285bf05ca1874a6385431722192c2c191568403069c23c8021002e058c41c882925561e9c2c4878307f61eb400983a9027216143bf83e90a6216643ec82010c391a9e94480e127623b921b6c1d1069d0b4676e821f20c907469aa865f047615da09cd115217e086476f40978c0607445e781390cbe1d141e29211012e4aac353413983a22f3c400870f0c06008465e82d10b4a04e2168c733179e0f14768948f08ce133c15184a910221ad209ccbcf197a1ccc0108139148e28f44bd8a3f05a210fc477836d149504e623c873b182a04e4420c8410f4d2006010801728921fbc0cf94ab0fa50746010884903a2169404b46a78e620e443ed86a72492121a0e8c8490c06008476881d10e621fbc105928927621714a59801b0125025e01083d728ce484447785c90e62531c08094c926b228144ed8531015e4a6c1c087b9283a013c4008249012e4542424c1630f4e3b44420c04f2991074601083c5108203343a2831303a2445c770828500e61a9447d4745a6aa1d12420c0212512197c9a780e103a2445a40bc023102d0b461688a3d12f628fc51a843f0506445a41dcee10432430241ccee32186086488e4829a2223b7410c90bc8b4b04041d094c88367008400b820b1052076c2d241ad800e06cc0d6481193662bac4dc47d7882e3d621a7c58510660ee426741898fae07ba080c1012332307c8c940eb9746062427580ea831306244088a83069e29d2075cad501d505e600e81789043447479c84032229203620191a090133b840ac8fde900b30bc072863510990b7605382dc8cc7198c96f480387f244fa3abd2df0ead1ad635a91528ff747c426291fa8fef2c6c00384df163d06b60d680068fd33a646758ec4819710d406592888f93412c7648221222d0d660b1935510cd058e1ac868f02c63a5a3e2d2e12a5a445a3e1c75d1fb212648cd4729931e1ca455144f1997a417c5df92dc82f3006c0bc84f08f7752cc105479b806e01da3c1c03700823a2a3b5cf2d244e3d523aec495092e3f9a3abcfbb2222447c08191008e93519c1eb4745a0b6135239dd2b11db901260248fa28e5310fc5464715979e1ccc0fd82fc82530c443628021002e1c7418a81290e2a1ee238ec3110d8a008400b8bcf0e660bf438ac1fb0c5e3a8c68585c903b60832387c021002e4d3c2e383bb086a119c1eb80c7075600b217fc28d1a150bf617e8a4905fe28e217ec31705f91ad68d582b920d51696944801d0b491ace751921120b6134232fc1fb04150abe157903e8ab3197c83142fb80560c5417d45218a4221048c94357881246fa075c6b517aa0d5c5fb40ad815a03aa200c2cb2a2d0a462ac90748193202414880c886670ccc220843b13dd0cce5a989f683a3074418940c9866647ac2078f768187030c06486b308011c2611d862c8e073d2c15c8f7a8def13a452146d3a112100c84942a78eae0a9a35acad515b91ace209954e8d4b29ec26f8a8089ef05ac27b449f8b2601b2241c6a30f050c2e0038129000e2c441858a3684073f04166914680df080c241849f00dd1a868c790f12a0a42f2094c31f025119b69cb825a8c2328dc51d87071495183e35a85f58da6100c20a8ff68be70da413045cfa87215ec38145b5897a13043f484fd279d16ae9628328897f12fc8208fbb059e447a17dc2fb14d90bf601582fd16510e161648384832b16ac79e8195226116ae2d5841108263d122d5d14b0b4f10547a14385856e440a0efc38503bd15d624784971f85158e8208fbb056e4402298cb85098114961b193cc89f3169c2d54421a99e1082200cf730802475a25fc6111f2a0b147e342b5856a0b2c82e4311861a0c4443694c316811276085953089371f1425e448790f20a92184cfc1059e451a094c30914b101fe094807e88df49f4425445f88de121c22f8f44890f103c1fa8f3e88df3d0489d84032289117e1fb913e88a7325c20a8dda889b1d74797443386f21d221a0cbe506810e161c293431e8910863e681d2870b0fec1c2439fa99e0fb40e9438588063cf21b7c23b0b090d0661f8ae92799052e26a84cf02962802179c72909ad0bbe1c09466808b0f5402242ed85f20bba14ec28505022dfc5bd84e3149d0a6e162845e80c30ad4030426f89160e7a061c4390185086e020849a829314cc0a4421388aa1f220d3c21b0d410646109883882f700cc0c84177837a25120a4c357178d018e7dd91112082132488f40498866519a022c021008a39cc02481a7254e018c99b819d0d8a0dd42dc802102f6174413693e515ea4c640a492c280c701240108063034e0c941ba838902ee4a9c362814883a310f422093691516138c60141498042005c2e883cd07a620ac9aa8148834f0ca40314177870a042413740818a4621fc576406387a6012404082e504961b1493f81a10726067c12892a706ea00842dc817b002e17441e692bf1096370c1f58063179d05be41492dc8103008402485b902f605bc1f582950b72008400b92dd0c5a))) (q (q (ReplayFast.packedGroup 6 0x4b1499b819f002e1b141ba85b90ba20d2403640c3808a030c123929f0f4e01c4008820f063e0bbc2eb83d681870b9418880450bae030c6fa92d3034204ec2fb8545241209349d891f700e20f5c17783932aee083a061c5d705ca0c44022801701864824a0087c502365192061c5d7008a0b942dc807107ae4844a3385d50ba210cc60683810c96093429e80c28d1f0f041eb46898dc2002c03d41d78902075a00cd3b1003113c629484f086771a4c19d466d8966524a2e0c1e70b81194e01080168c73191c42c46218bc220922d8c6a30f41154e32585528b5b16a42d6433b8d3e0cea1dec3bd0b6117de3e28125052a3f5a2acc0dd01b639fa0adc15b02be3a4226ec5f721650b0631c88072435046e08d84dd058218847cd42c185820afc7d3411b8ab2046c83882cd1f31137616182bd058a3fd218fc31f1a15136e26d8b5709ba292226dc4db0ded13c629984f08c570b3c74c427384e64a2230bd265220d055e7e0914720960b3c7e091471d92412c856858f02b2055a2fbcfa9059e40922dacecb01b23d0a2d8c3e3086916961bb829e82eb05d41814277847209da12bcd650e6a21da00cc0171cb60062061c0c3187e095a2c1cc150e0515f677882b91da5158e2b594590db10db682990b3042a3b3a1a6c003070e0db41a6452f85c60a9c3dc44f18a3e30c2176c7c1171e13c452b420185da0802296c21904223a82290d4fb0981145e5ec93cc84ef18e413b431986320d4c5ee45138f5e4092283d1431f12035c77d44f189be13ac52944d9956a029c4dd44d3a93248a2261c2b3070a40fa084d249020f544408381090ea5080e1019126842709e410982770d461a7c31c810b25c911a631c921a870f0dd41bb8304869b217c1c34305860a24ec26c834c860b1364182893a880314ac51043e3818e211a1dfc51710a50ad615a94e8863f0c7c751439ba0f6434c10a8eec870f000c60a8d1a86db12546f9435d8a5e14b455b43559d4601b218fd50f23ee083218ccafb06aa2b4a15ac2b529d50a461488401212a0b347d0423f86322fa418f823e8607192c28942fba9160e6c00342ed8d12036c06e8e7684033cec89380d91d85069e58a8b2315521d3c58e40e18c864c3a038c1a701c201c493d85d10d864b741bc8021002e16e4415862d05d9069e03885d7034e1f1407085d10d86008400b92d30b72067c0d18349110a0bec10041a781c201c4181927b0ba2175c3618021002e4b4c12a818d0b7209340ce819f0346185c43787370692069c88743598fa6176a1a0d3cd04b90c2e75c82651d790c0e129868e85f720a417d840910750bee73a82191e590b4604d8340852b540ca92899c835326c44c9835d137904e609c81a9082610548d941a99ebe10447ae416f83520bec18540e180e2038401080170ba2175416885b902c6094412382e50e6e05ba070c0710042175c1eb80e10d1e0db45e7814304aa0eec23c86a910220e1a070c07106b2008400b882b0bae0f5c12982470e6e22140708521052a0eec31592330f9a13f4181820886db01c401080171056175c1eb85d50ba21a3c5e78143077632f4315846508d212f423c881103b641ac8c992d119d50d662dc85d50ba2008400b837505ca5124128819f0d1e0d245e742d1979e13c438a41b387ba02ba09cd199232e105c7a94097836625ea038c09724f60c4416883c5012e1b0c01092d3089e067c30192530bb613542e280712512082c00d82f11da24ec404940718d8648bc2ed92530ac249ec010807124120eb494f801302c6533c0d3882080e349ec2ad84790962128c29a955d00e2069c41c813907ea20ea0d3c2010366069c271834f8afa2cf2038cec1222644647dd90ab00e10b46168809724f60c42168c097089e025c36185db2452067c91792530c06158493d8021002e1f4c1eb82d1069e0f049d894c8869f134c09d834e85a314d4168434f8bda17e43ab87c300f90d262c288330a0d0bf65a58a4109c62d3a168d4c924b6040211fc31914ed080660789ba825304a405741d1847a16120d9ca3d050628d20d4c2fd0615069e5a08283161904a6048823f0b61025e04b802102520c4438e80070b7e0b94362836300562a945398aa314621c1c21c922f0e51031610e82231d41025e04b806d028603141e283cf1da20d62062c0970286069c0368021002e031495581630cbe16942e483c90bb20db2062c0970286069c03684c30042005c06283d70ba617641b6834f02c620e4414857b2b5616243c1861f0eba0ea420a877b0d961daa062c09702860f24062884102c503161e4956500da0efc32f820f0b921cc4606823b0b62039c32f86b3041e1cc451587da812f025c22283cf0792174c0628bcf08ce1ccc0d492ab249219b20d4d48f0b0606a48ab879304b609743d3801307d214c423183e30c3906a60108017291e16140e895ab291e119c9aa82a309861ab42b18021002e16142cc8479035206cc32b86a10f0615fa0d9d4c72a12194c2a141a98b32008411f8249015e3d248a8802f0c3a195c2bf8fd905924192062c0970bb2174c1e483cf088a008400b81a704020db406292ab03521a9c336804d26b202ba0d4c5d90ba6008400b944927e2067c0d09289041e0e4c11d836f0e7e17dc0fb40c5812e008400b83c90ba617640d38445079e08041b687b9062611e43d685850b32) (ReplayFast.packedGroup 6 0x45ec0b883c922e105c602e925680f305c403c910d0ac645c402e869d20c2087c01a82552306162c0f794df0e46037496a917b079e45ac60a86ad08f204ec7ea456380f20f241e2917b22d6101c12a918280f31a7403c82a71faa443434e90610ac63b6410f93890e461b8496a86ad22d60f148b8805d0c191ab634e90610b2250f22b1c69d20c20f4c3b2916a80f301e40b8c0451db101e6886807922d61a74830910d043e05c460a40798d3a418410f8035079e04348bd83c522fe03748b884c500ba537c2b180788d530f3c079802c8d4f00844d546a1a4ae01748b8469d8b6e56ac8c184251ea119fe27e8c3e865f056424b832e8c8b32f4a3389508c7b1914983463985aa2e5a316c02d04c118ae337863283ef07dc2fbc20f00e11796ab2880e8bab3bbc10c90d48ba341a41fd906e8b73016c10a857c8313162c0c4435fab0a0d7c7fe83ff1fed16de010802c8b5b16dc2e8863d0b0910d62d68434801f008400745b5a07e1c648514511889248ba235c511251510d622183bb08d64cbc21a45ad88860eec269c69709a5169e02280f281ef011407b42358b3a08d22d2cc1d196e32922c1c5d310c915960888a00827b14d4231813d0aca1a74a38442783a60b8c213457d806a4eea2b3c727272906160df81848ab32cd45a38b0b268a2d6a2abc547022915161fa913c8a83128c1d6453f82fa3de2297c8150a7d14b686b84368a431a5c34f867e8a2314b4a5e4509985e087c18f44b780b610da253d54320f50c7e43a831e893b1ba409644779e0a0b3474944659ffe0b348f742e98ab20ba221bc79b006e4fba200c541086d0cee40291568133141404c430390365142174cacd0a522f12070d133229e442c10d8fc4819f100450e400f8652003c35e802d002e190c935400f8a5e00b4070800f093a033c924836b25b621e2067c0e1001e1274297802d0d8a501c19d924927fa4b6c19282e303a617142e48092801f0ca401680170d8a003c2ed922f08ca2072007c4450a5e0e2496986c506ea00b40708017064a174c1e492ab26aa0c0c25b8521001e11dc32581d305d20b9ca8893fd27e2129c0678510894f142408a4303aa220c9400b84a70a864ff49f8864b03a60ba417385450606033e0dc8be5019d15162a18505008a077c61780e50f722f3c15c870a8a7b08f412c452f81c25444070802d25560982283d14b0b4e44c21c0c507070113fe95f874881c30ca401686c501c212f400b85db245e1714a4d84658fa61194192804507ae3e8c0a644f1aaee0c9218cd35508ed0386194801706320da40704319805a1b141ba84bd0982113c00b85431722118c27f853d0ba613c418c95ab03a60924297453d805a005c29e84c1097a113c2a184ff17221b141ba85c903a613c438483188a7b12f4260844f0a86118c5c8802d06260bb40ef8281179d149e202913286af21841ab44f18ba6113c26084bd0f5a2e442a185850632118c2d644db90d23bba239c837246e3a7c1088eb286af0d5c7b543198632150c31c80be88670c4c14082ec870b43ec0428f7886bf10441fd900c863f3bbc77584031cf10ac61588fb885fb3a1c3158ece85eb3ef41c2904285e316942ab42798726019c13c414d8d4629a417a814d152909b65de84e11789082689784971f8107a6253813a8323113c03641138a96153c2a88c02805b16f4022802c818b1f24032c0c508e500b6032802d002e044c93d824b0baa174441592d3033a068c1b582f90f3d054626d82fc8227175c032802d04aa092c12880170b7217542e885850226054400b837528920be40cf86ed069205bc3e283a2822717442ea819102c60be42bb81130c5a202c1784151808a005c0a887c504da4b720edc9a30a4e269a032c5b90b7a01940168255002e0c941bc862d0bae17542e88209078a076c325935503d24a9c1b541e9808a150c1a6854482a325ec4dd84eb137102062a3806f889e4a9c194406580ca16e42de802d008a095412880170c460c9419483790c5a1b141c4813b0bae1744104882b0c96003c17c835f00de159c0a88081063e1bcc0f440658652005c2dc85bd00ca1744219882b001e12da24dcc150b06035c2be4065805a0ca41c480170b720c9431683790b7a01941af411ba096449c1648fc0805b16f401640f5804603d4120402d89360b9401680170baa1744415811b0739126e2dc802d002e10ca234cea3292d10ce30e85d50ba217ac3b78433273d0e1e428853d156d0d362788af915f6147457b402d8b7a00b218cc49b0a8d0a560e689c884db2f3c0a18b2126a90806517936d1461069e1418b008187030c505843d17f9030e21d844113f900b602280170b7200b417283250c5a4b141ba80c3034e1744104882b0c96003c2a184ba834f005c2dc802d05ca0c943169337033e067436292c506ea54442eb85d104da0d24104864b0626150c100831f0f722be418c402d808a00b208dc379070e4b746e4402d8186005c1948295013a094c12693b11cb6544408d85d50ba220ac1a683ab2b5e00b4234808d2512154c0b18c1b034d0d361a687ac852b0c4419485b50bae1f1414a867b231a562c4bf45b586220ca495585d70f8a0a54071918d135626f430489ba8ab3149c2998ac88a8b0c7c189453d8a522d8a283c5e518350e064d589d304fe26fa18fc5070ab216d2061c0c30652)) (q (ReplayFast.packedGroup 6 0x3f1406b80cc82e34aac7688fff0b1a17f47398e9300b656ac78a8fc51786035c10c93e881cb56ac9558e7301ca3a4c78a817101ae3f120b8d2ab01ca56ac78a8ed11ce63a4c3d38011038a3ed47e280cd9ffe17d42048793202e10649d6900502e23ebc066928882e308641db935702e10716ad581c5045609720e2d5ab2556039478a8ed11ffe39cc7498cff0f4e004c00882431f8a3ed42fa84090826405c80f83c907da40140e28faf17421c4c9448a0904f60e94282839f0ce60e2c14441c581ae08642cb941302e1060606b80dd1f1503963d3802f002256ac76892ab1ce608c414680e50bfa06040e2824304e63bbc272877b01f216841924273857603f40ac921324ca1bec1698781041e512c28d913321f60e1406b852c838b1c141804181857619fc29f40e5ab5603942b987a7002200bc9d082311ce656ac1808181051a3b440f0825d06060b44139928903ca071411d839d0c561b142ec830506ad0c0e895817d1e890c0678c8ee885a30a34180817d05a20c0a180c15901fa3dac7bc8f330566125c02d82190a1d0396118828d2b56039435f8f9081cb090c118828d1ce64e843d3802f00260044ad58ed10d7e3c142b38713251209ec18080e50bb2108235fc6a30d5b0da419446a3848639cc9d08ed10c3a17b42ea83d70bba30dc3b7814d0649177635982ee8bab17642e9876e84631e9c01795ab1da239cc11885d500f23b5c8b48f4f0d7e125c0bf8243230243b433c949303ba021430e84a50bba45f407f87f522de0f2420491788bab39cc9d087a7005e005400895ab1da22e842ea82430cde3e442b38f048cdf4f041b3941c8acf05648f790e3229e43fc24b805b01ae086425b80770ad6159c36c45d583020b8c2b9d1d502fa3e42171c2e30bde5074a7293c10cde199c41181d284631e9c00895ab1da24aac7398231069605f429f86bf1d02512c5d087851e661b8c02d860d086f08647a242318f4e0044ad58ed11ce608c424c86bf1dd246fc7b586a31742056486784b701ae44aa118d5ab1da239cc11884991dae45a47a7910b02b2163406b8409086e45e402e83c922dd08c61218e730f4e0044ad58ed1174215cc7778e811d9a3af475c830b010a1394204877b1dfa1ce436583c904623bcc19582db041a3c022b9c7a700222e841218499005e56ac7688e7302b2146c05385d5010a01d228dd21d1ef23ccca25805b0432146a03ac15909321754356852d00ea15cc79946ada26615cc85845d5a1f642842b9c58d096d14b60ac849900ea1634356852c80eb43542ea805b04ca01d436c87390e4e08cc2b993948d5b12642c6840907921ab233fc4a10b1a1dca043c385010e19fc8ed470582b220622cbc05d0b2e08649ca41818e0a06040be8f8e8e0b3dac0bf91d28d7f456c0be8f4e8ad3178c2b446ad9dfa478435690de8d47161c2c691be86a32e045a1828113f50186030835123b51a763628184893f127c7d080331d411a362f794048b9f128c1d68013002a173a344c58b0f561c940f945a185a6135a083c1070909118623082348b2700fc2d08d490d121c8a288c107240d130e2c58c8c88cf1b2c3d183b507b61162230c32b04190d4616680fd0bc61182160d48f1d46164c2688467011a023c0cf82c106a111be23f953e84df05641374131826220c2215c42b0f561c9463f43bd8e421f54391803f059e178455d869c803f007c1de42978de60a5a20fc6bf083d1156361851085c71a8c1714257ab72095a0d8c1b108dd0ef600883bc8583115416041098de604221b7c34b098507960f2836e8b831144016441f8c8e54320c2c5b70bb502d605a816b07b6061438287990f6a107c34687e6836701340d94531a7fa170224fc035007e3a4223ad3a909fa15ec04a8475286204421f4c5b720460fa478b849f082a400224fc71507d23c5c2db840f20450fa62db902307d2404438c85b720460fa480883fb20010fa62db90230e3a4004203901907921c3c7d3804f0e3a02442db90232002101c80c84112042008400b8445089e0fa429884fd093d1c7601095ae8e1f008438790010e3a56bc808471d8e1e40042db90230e330fd438ac3cf20311c3e7e385b72046011474a84072032165410f803503de0fec808871b0e4e1b2c38a8fb100b61c3c1e490068e1f165c1db93950e1d1c566818fc70b6e165481180451d2a087c01a81ef07f6404404884072032104481083ed289e17640e987230dc200849d883c90e26401c9ed8fe68e1f10643c98fb68e170aac03c4175802602440ba4709a51201c231ec411100517362e6863c8e0f4ec4944470385aa2b0237bc32d16d11bce2db92ab008a1cf401086ab0d36176c1e78003190a2b1c38d87390742008418386f307f63684976808f28223602379c3071c7a36549768083011e35f4132943e8ddb00841c046e980422762246d1e723de12347ff46ad82b212da29fc53f1ffd1aa640f91a9101a3d621abc35710c50166004805904661a86131928885c71a5417182f08d3b17849cd4563a6d20ccc18d881089cb12842724221a5aa512a0f8c58f006a0b1411081f080f3443434e906100f23d440228ed9043e158c8b586a10e4654d435491828d43443403c8f51008a3b6406b869d20c2087c37086a10ac60f148b54563a21a01e47a880451db2035c34e9061043e2b1c39186e10812) (ReplayFast.packedGroup 6 0x59e7718ee1081e39d20a9c2630c4504ae01f812b03e501ce528807316f22e2c3b394be80e72e2c01089c702a62e24528807309c62e1c21a843d170501ce01089c717161ae417c837d00fa054c5c48a51160e01cc0b3830085f32e2c17c8a508603138c5c18435170d0be618b8b6c84c71af4131418b856e2d1203cc74103160fa415b807883170ae40c54107820e102420a90de820f3ccc2038f308007000c08342e3800611d216ac00305c50b4600185d48583000c16041b3800606ca163c003061d0afe00186328553000c2d642898006109a13bc0030ac909ce001858284df000c1a4426380062192119c0030c3505e600181788463000c27c422f80061eb2116c0030edd086e001875280d3000c034420580060fba0e9c00307b9071600183b88387000c1ce41b980060be2088c003022106d6001822e834f000c0e141a38006074a0bdc0030371035606a84632aa104ce3d38ed100221c22096c0030a21008e009802281ef0c74a7740f58b921a72078c62910f5008e011827681cb16dc92940e1865201c206cc02d261503367628ecb08223b32065c495092e0fa2054c10b0909021e2e39365019502160438fe9079e3fb42db8ff3010a0fd47f54085810e3fa438e8f0d0b6e3fcc042840f1fd90216042808781523a342db8ff307aa021a044c0890b0a090432680f4815302a47cd85b71fe61054ad58f0c81533ef410f80030b6e3fcc13a8c15082a10441fd84071fde11e47868ff11fd611d47f64087880e3fb2042c3cf1fd101de15e82a9057e3e5a03acacf2a3e098202fc58f059e164a001c003079e1aac0da869b034603dc01685da80070214183837706f2017c001809d0de6021c38b8ccf1ad636149d082b3065a18e46c4400380be000c03a889480bf017c001837706f601dc05483410b4902a603b807580ea00b203bc085013a021c38b93a10de60c1c03b8ccb1ade35cc1598702810b017c183837906f63634054809d0de6021c38b8cdb1aee36ac9d08265010a3722054c05f000601d464d8415005a37c2043c09d0de61ff2042c2d5055a2d9a03bc30704ca0ddc1bd807719ae369c15986f680ef0c1c1bc837b06ea0dfc6578b7505aa334a02fc08700be08b404e807680bf017c0438003072e0c1c355869b06f2093c03a80cd0152094412180d90e2e4f2420a82f11ce633fc7348c751b0203ec16384a1010a05ea06ccc93084a3702066d3a10006094422940a9860e0de41bd8375042e0b5459281a71359017e043805f0006027420488950bae366202fc05f191d021e95586f300ef000c1bb837b0b6e096c9e685a480eb0114078405f849e08b202cc3e3086100367a280d92289002673987a71da256ac008802f019a00247778f79001a090c899838501ae01648f7805f22d22e8403a405f9da2002402c91ef2b5639cc777800d0f4e00bc121834b019a00441394059801a1e9c00a8230801b3b44ad580091ef2000c7398eef019a03943d38015255646fc006805f00b244cc06b807722d20acc096405fa3d646fc8f7868308ca19745664059ab560972006c0091da246fcad580031ce6033407287a7002a00341719169056600847bc8eef2266035c4cb400d80123b448df95ab1ef239cc77780cd01ca1e9c0178011255647bc232913301ae016486a820f17420b4c8b484d70ad21d4424686eb010e02a2004ce732b560024740805f01c200342098f02801b1e9c00a866f0019038673995ab00123a0402f82431d9a033407287a70026004478284a110e6038415d8ed717420c2c5f28133157905c6010899482673b4400740e1848639cc76680e50f4e004c070830b17ca2ae202fce7300123b34ad58e81019a03949558ee900be3c1423b84a101c22aa4010899701b60a041428efd15722b142e985d915e904b6010899681c3033407287a7005e0044739820f17420b4c2b48ed680bf56ac12e80091ce63ba47668e8118ea033407287a7005e005402f80771dae03f415981330df21da45548c750042265c06d82851dfa0d8432b85d480ef0b8c9e0941d067e1a0202fc4790916187c2f68f0080b308645544009819a03943d3802f1da24aac02c805f00ee04b400480d701c104b635f8329019a0394962832514d20564100407780be4e8406680e50f4e00bc00a95ab1da201dc096914f05c6065203bc7a7002a017c06680e5005e56ac7688077025b035c00440778b1a09bc2049149228a077c0ca84fd1d0a17e41e4831880bf016406680e50f4e00bc00a95ab1e6610dc02d849702b2183402f86d90dbe15ac2c687270df63e44102812d05a603f4a728f4e80b3033407287a7002256ac1078ba105a601647a78159092e086c07e83951f2215bc63c82b30d7e3daa02cc7a7005e039406680590013056424b8008801b19e43514009801a01dc004800b093a02a2006c6df0dba1bec373800d0259016676887a7002200bc07280cd08122e841cb95ab01ae02840ac849702e20e54096856d0ae21bd4364873900ba01648739139228a4eb40ef417181fa442a066c7a7002256ac76892ab1ce63a4c78a80cd0f4e004495581711f5e4a2413195ab1e2a3b447398e9301ca00bc0098fb5010a3f1413d80d701521b942fa873907d616641194171838a4aac0b883e92b561e9c00a825d046319bc35f41c59ce64aac74995ab1e2a3b443d38011019b)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2a122c3d30e21069e00081a704890b1e02984b30abe0b1a0d3c069079200040d386011bf5069e00081a7048b180439541a7834e0c143c88725048a175c70c430585f2011462e4245834e0e140d38d932ac24aac69041a78c020002034c00100d232040d38601193d069e0d38ca307921b020d3c069190200041228479091e11f46598cb10bda15e465383fb034d091612286cb0ef61e343688069190200042a6854f0526321c0298cc71962116422d856f000a0ea2122c2f90489037e2f38105071d01a60348c9f061e01a464f804101be11e400084a519623f3c36887810b6e32e42c483a880d3037c23c806881bf0c1465984930d820f541e480de860b1b0418283cf193d0c1624b86c1060a0f5461e430580d2327c000854f0a9656440ac8cb109de17b43d88781287a16240d3d3dd197101a603486c081bf30f400c8ca280d30f0c651801907a630f2000c001079e037a030c3c319cd00662a7854b02b2192417c400180d2000400c95a9063a006603080010b6e069c1ab8019060a10441d083f91c7d0c1600081a706ae018400c85b71cc20fec1d08e38803300040d3801900d20cfc2db82b999fa104468041a780c2000419685b700d2327c70c8e1307fe380404881a70e360e840578ce1009e0dea0d3c5b71c32000470983ff1c020cb464f8061074201a436580df0b6e38640008e1307fe380432c80190aa215342a582f91bf6108c2608bfd17f6107c5ff401980c2000419685b7034e327c70c8e1318ba0ffc00c8e00834f00040d382b918e1069e06f85b7082203b61ea8c7680c300040d38061060a037c2db80ec860b0cb4122c0451879069e182800101be0cb41228c9f19c203bc074804d034d091612280df00d2512c3bd86cb05f210441e48e28848b16dc0348da328960ddc3c2815f0e4a37740048d3f043e2b1a076c0ed04890d5e196830f8b6e32e42088cb2860b046400080df0aa2152c05684c108a2111c5fe424598e2104463b406181be0cb464f80ed18b9000606f80690a9a153c2a5800106ae0c141bf8ce1093201840768c5d02b209145498aa108c62a6a122c5510a9a112c544853515090186034835706fe338424c83050b6e386400083951a42013c122824f015e35ec6f2808301220c3c03087971b621d0c2304395800201a41ab837f19c212642a7854b18fe1c6c39187870f660c3ca8f954918b90c3e048808f061d0dfe182954100010c160008357060a338408480de860b01a41ab83051c1a4ed43d187e10f561bfc2db8e1901be03fc91e8de506fe484c1c2c3d518b90dfe1ab800100d20b3c1278d2086f731fc69043799a020fec676435780420d5a01bc037008231021abc2b900020de41ab8c6507423104034804101be564c63684fd088a496a1abc0df00d200dca25833f0ef6564c36582f906ae0dec6768b9919ed0dee1d0948686f301a42db8379006e0cfc1fd95932b390de62db83fb18ed0dde24a854f0a961df4a2543579c460e846734001865a01a464f800119020cfc15c8c3c867f12842a7854b2b36512a000c32d000207a465842b987aa037a000c32d01be01a422b800081bf01a406f849906ae1cba06fc33f065a1b042db868b00d20ae439583770cca4ed43d587a30e4a1f8490484b10e5e48f406f824f18fe1b1a1bbc2b90e560cfc19686c106eb01442a042b9867e01a42db868b065a1b041ba86c7057219941fd868509fa4ea42bd959909921cba15cc0430a9a4ed421586890e5e0ae492786f086eb0cb436085b70d16013c1fd868506c3024401080ae86af0cb436083498042544219fc5b70d161c0419f84110e550cfe380833f06921cbc2a8854f0a960f4c1e287110c760564aca4349865a1b0438085b70d160ffc342809100424bb2196c32d0b6e1a2c1a484170e010d2619680690b6e1a2c1a484150e550d261a486650b9e100c3424349882a1cac20b8701069212c439784c31da21b1a1a4c4150e5611fc9da87ab0e4a4a7c3638c7f02761cba1a0c5510a96044c2318bfc867f1244034432d8b6e0cfc1e78e19007a0f2471685b700d21254a1d877b07aa1b2c196433f879e01a42c385510a9e0f541e4841518ba37ec02e83b50f221e3439286d10f62100c700833f08f2126423f849117da33847068e1324ee15ec6b29438867f00c42a7854b09da4ed427786351c1a05646e78ce1255634840f993bd042a0ae46aa81171b610cb617c8c76863b125403443198792389a18bc3d518d900062a8854f19621224ac993b5000200dc3d28c3d0d9a0f2c1da8ca2861f35ec1ef8e008617169c016430790662bba182c47f1c190c062c783bc83c3098c9ef4127824e2cfc1408b7c81333f3c07f86ce80d301a42db8e6a80d302646a281e1060a32fc18083fb00d2390a180c3010ca90c1632a841506030f3c70f40998602387c04c8415197d026604c8da485f315442a78dc4813319541808e1f07f6390c17c858b043e0264717842324b6104473284fd04ea3972181c21f03dd0c061e7865485f331ec17c8cbf07a6105470f42f98caa0be41e88e1e85f3195407683fb0032390a04cc0430aa2153c10f805d03de505c1da4069848a01a47398c7a80d319546d284111cca360c0278091289e02bc78380ef05f238bc2118099043601a40a783c085f315442a7805d076a1e4436b859704d2359a131c4470059) (ReplayFast.packedGroup 6 0x4ffc06f86790ce219a40f387d300c20a2400a8c3905d618bc087836907a60f3c1e287a7062203a436a87f91d4e103c75a40e984021fe416e831281bf0d9c2f794f481a7008400b87d281a3190c34040b791f61a9427084eb17e10006000859e8133000406940958002066a034c0010fa1018633886690345012e17a836f05623e5201ed07f06be0b2405b4037806e4514293914a806f00dc897840b226100de2038226800701fc16f84be8003012c001800107921b1a000c113000200dc02084970a9e152c0ac84ef0f621e041d48589007a000c1e482530d15012e001804b00c20f243884061806e000424b81590211012e1e680038006012c63083d50c75012e00180370002125c020854f0a96056408484ef1a4e1ec43c083a90b1202647164001806e000c01e8001009637ec31d805107a20eb463084a90355012e02583c90e55012e01b803d000201441e183c70e22564404a4037800600dc025872f00c23382025c03700021804034872a806f012c076804b000600f4000872f19ce00dc07780e90222114406f847901a24fd45ed8501099a086a06fc4470682567a01bc72f009600040168d0101be1454252803681bf00b415c403787f600da025c04b0006339c1e4872e8097037c02582930ef61e8c01e854d0a9e052c332845b01f649220a5c0df00060a4c3bd87a3063215342a7845b01f6492401e41138226000c0a583cd0c75052e1ea811380061c441e48c608213153c2a5877d0525037e03492ab0d8d01a6084803c8097000423e848f25de3952001c069075e000c00cc04507ad000e025800300d20f5406f8c771c3203b46808497003103b6000803d009a331a06fc04b0aa215342a5802d04c611440898c091516118c2e5404b8006012c01e86651cb2037c63682f90f161e540768e3707be09346bf40ed83c200f206fc04b07aa1992001c045000500de01e8ced05c633f2001c0690096000406f800308f200dc7068c5d095a006467040378b12104423c804b000203b401b83a90ef61b2c17c8c6d094a31c2076c001096612b472a40df80d2012c000872b0cca1c442c483fb0bda0be434286cb0ef650f4208872f0af21c02001c00100d2012c0018d4f1c19000e02583fb0006104406f40038b1216cc20882f90d961dec01e8001000650f40a582e301d9052e17c86cb0ef650f400087b706f1000e17c86cb0ef6012c01e80011caa50f40018cf681db1edc67e40df807a31b463882e318c9028601a826a8133094c01e4069807a0144000804b00d20f4404ad56b0cc901a6000804b007a18049048479095233dc00c8c6c809701a401e8001013211e423d8481012a028406f804b0c02000c709409980d2026405080ed0e56338400c838481db0f3c04c80a10e5e006412240a18f4a1b3403480010c020c1204cc0690a9a153c7e780df08b603ec04c80a119c20f3c39740a1800212d43958db1241a065c9ff4099807a481c04ac03d24123382034c5510a9a153c23e806908b6116400280a080d315442a787a50da21b343c083b3076a15ac95b404b807a000437880a90e0100f604a835701da01a4025803d0aa215342a7847d0132116c22c80a1801615bc1d883b48133012c1ab80ed012a11f4034803d0aa2153c3d286d10d9a1e0474483b2812b0d5c0768001065a02840bf80990abe02540a5804b19ee125c00c8316812b13f404a827681db012c196809900d2114401684151c59034624b848f19f90286034804b07fa105471f832d0b8202662a6854b01322bdc2a88c09065a01a4223830e813301a404c80a700961054163814b074e153c2a580a1002e0c74509802d0776097c68084fd07c22b841838a0a814301a40258415029615442a580a1151601142db846d1a010286223832c81330cb42a8854b15ce026422389a2813301a4025854b082a1544573888d0a9e2bcc163814b065a00f41d3839701a2028412f802d077613f46808e591c5a2b8404c805d01d90c762a8854b15ce029c50142c7865a0c74223814b009601a42a8854b15ce2a2c1638413024633f218ec02d067d0b1e0a5804b074e15442a5834109722ff20a5c04b00d200040a582c706ee0ff420a831d1c7e19d42a3437782960004259831d809601a41fe84131c710b1e0a5832d08a2097e025806907fa10540168e3e8297052c0bfc5b7067d04f609e869502fd052e0a584450659052e00084b30296152c2a8860a82970004259893706ae0cb418e8793029613442f493dd0cda06bc163825e86af0f24196431d865a01a418e8112867f012c0348415082639820cbc0010aa215342a7854b096612b47d58ea3032d0cb6034804b082a16dc345430f814e28620d3c51704b505fe34980d4809701a40d3804b061e0cb4670844f000215442a6854b088a3024573817f02fa384c6f286790a8e118c70680452b223172196c04b00d2153c2a5831d15e6044c22380a714250c762a8854f08a2110c57180a713fd0c3e1e7804a8357564471341979846110c600404b834e01a4395872f032e01a4380817f000215442a6804b061e06ac572430f80d21c040bf80010a9a153c21a81ab15e1012e0bf85510a9a153c2a58ae7111e2bdc57983bb145e0c3c02581590e210c3e1f283ac832f0004257872f0f9e005402587112b2219942e78bdb0d0a0c3c3f58196861f00042a386750806)) (q (ReplayFast.packedGroup 6 0x1bf404f94151e82124c9d3914280f702841e98ec9078a44dc02e80291f820564768904b020211ac03d40a1814200a41048fc102025562050ce73014256ac18581c0814300a47e08ec902b208248978037228e412c09b84e7215a441c01fc5ef03c605fa01bc0291f8200dc82582cf0b1e00fc89780a101520114764846b02b2040c9899107022e4502054c03f225e00a47e080370cc2412a050c0291f82445c01b904b093200fc89782cf0d0e0114764403f87a600dc82580291f820b3c7648159007e031451b403f805200dc76485fd02ae00a47e080372096056401f85b700920b4c16f86168093082c3988322806f3b44739912f0b1a00a47e084990bfa3b240ac944b02061dec8838739006e42b425b87a7009e3d04024820304a20702024c0291f820564197931302fa027c8a09127041a13ec128832b21ca08d48a240379d9200a47e081590206441c3d3826900222e840314029a556044c8a0802908fa11ec08d912e8053044c8a0904b0052450c01b9117009202848a385e10b1e18d408586151d921f941e992d5052644ba050d04b0052450c01b91170092044c8a080a1220e04f489780e7226e1a1c1e68ec8814300a48a18601281202a40e04049858a0aac15e9147220e449c259868c806f04f401b80450052450c08983d70142012494c84b302c90286897904b05261e14392859101423b22024c6b303fa4a64024842902a6059209ec02902374b5c8a140378052450c96b9558805300a428a85b7006d00a62db80288217163c1628635274a07c2014c05500521e248a34029a09645142c58113228217f432c83d31d920a6c88b80290e461f9495d846f224e059408580a1814242b2085c10b00aa0b7c0cb87f30726082a014c1132282412c8a2865907a63b2414d91170bc21e3c3d483c5226e0174a1084c505b6441c22c83b5215a042c5d084f309ea10645cd801b005244ea089c5b703d2043401b4101a0960464184904b0232046c15b910701bf037ca0e40eb82b62022073d42103ea0a4a06ac13b14f20012048c091005a040205bc535027901ee01f93f700f502c6ad7850a815f0b14385407980a202bc0168ace80d719648e6406785a60c9a031c0630d7a1b1436185d90d2a16dc2e4802100ce0f149b2806b00f2015c12d82370456015c02a87930d520114010856302b603140e5407980f2006c40b4079808a005c9b9831306221f12035c0670b9200849ac819880cf011403880630d2a176436183d70d7a1b1434985b70b920084033935900d60e4c13d82ef0bba2a5c0d785f925da02fc5ef87c701aa5074056817301cd01ae022807100c6176436183d7242208ec035806d06aa526c685406b808a08ec0388021002e48440358b211f4501ae02280712422018c033824904e208dc35e86c50d8617642db95c1187e276c0758bcf061a0d1a033c0630d8a17642db83112991018e2db85c90042494c03183d507920f3c227807100ce00440278053041e4d545e7806d062608bc0f283930342512418680b7050a3b92033c7a700c716dc92983d500c616dc2e48021002e019c11d82bf00c606d42db9253079e01c4033823b04e211143c983cf00e216dc03c806b0162067c14b40b1879e0cea03cd3f103ed019e010839304b606840d781b280c706d42db9253043602c41ea807100c6068403394491a160c4403c844f0f71018e2db9253036a086c05883d50b920e4c11c823b0362512418880790b6e008400b844500c616141f581c5045e062c089864f02b906c60108017033e0f2422781b10b0a08bc03640b18b6e494c1ea85c9038606d42db92530872008400b844f0b0a08ec1c9827904b6096405881a11a1602741a59449043a0c4c05b828525d6198c35d86b91545087601085b724a6113c2e481c3002e161411d81b504f2342c5e7421b8b6e0f3c92941b58b6e494c2e481b504360bc400e820f079e01c210dc5b707aa494a0dac5b724a60f542e481b90b6e494c010801707920f3c22793550b0a01c411d82eb04b6068c0da924f283a192c91d84bd06a9079e812904d07ce411a0e5ca2312f6292c0a48a3a80173524391800b0395001600281e71fb100160028fdf0436175c7f2421b84363a2c20a8f0b04463eec28695ab1f31086e00283d51fbd079e10e8005844e3c2c0f38fd9000a1c747ee400583ce3f641138f0b07ea0fcc1e992091fca3f8c2cd8e8b078a11e410d93a71fb63f5c1f4805d083613142f083b508ce1e3438d86d108ba00143ef82531f31089e04e84390616103c7f241e7844e3e642048f0b074e3eec2038fe5008a3a2c0f38c1507e210147ee8fe30b464ea420e422788123c2c20382531fc9008e0118be4844711e41118fd9082a0fec20884071e163f747f18fdf05c61072111d2091e16103c10ec3cf1fbd086e1fb82551e150806311948b02760fa20f3c21f04463e620f0d1fd0cb647fa0edc4450b8e1a720d5c6bd0c25066e89984cb2259049e09385df1371065e0858d2e83173b74771888726bd060610e82c3271105fe30e86bd05520d620a5c57509263efa089c5d120c904460ac818a821f1044203909081db03b412d41099cf63bd406d8ec6801b060400640fb83b603be2948533143d03b694b85af012617ea074c21f04323e4a06fd2170cee03a401080de81d30d9c9ff842e81bf17bc1b382a50542) (ReplayFast.packedGroup 6 0x3d6c7aa81d7098a017421d844128460ed20bfc17f081e10348d9417f9ebe102c7ae4179881e467c01c91ae82eb46747ac8037234e4b5c2518173800a00e48d241398b6e04e20b2c0eb02c901e603c826082cb3ad451b4093897e493c0494157a1ba47c43fd828682ab02c403880630f7505367e184111f7d02c6058802e8227264450f84eb144102c62db80b11da2093c3d3832900260da41c582d1245e4f5c41640b180420ca41b1832507160da411685c92aee01141c4862325a60b4430e85eb0bda0b6406f85b7022602c427f809f095e1812058c14d07ae12bc05841138b92150c1a6811310e22f3a058c6050162069a0a5caab050226720a0c02127620402095d281098e136a094c1e3079e015425884b5095616dc0d5812905be0122094c6032aca008495581e3103a17ec2c085850d8a04a41ec41258276049400241238aea052c898400b8b160564005953c815302a40a040d18b62120c31840a98c7a066a043c69904b501ee0238154807b519c043402f8b6e16ac01e802f04b22b3c130801f0042005c19483250d8a48543f7819d29ba055c3a5403d805e09645678261003e006c01085d905a211141e783d5001e1e4c297813f27624a2443892ed015a00f458c402f803e006c3d38ed12b56004c2db825d005e0b44222800f0f26155a017c5b7005d012e2bd8299048100beab2825d06520c9436292150fde06742e294dd01a60a64a6a401f805e17642eb801f0b9209f40108017079e003c0258261159e096411d858504de4bb40dc82a70359012e017801f079e008400785d90bae172413e80172b56097411d826f00d900be07a8328803f006c2e48c370459006e01080170b7a1af4348801f04b2006c2e4823b057d006e2de801f04c2008472d8259159e005c068869100360634a6e82d502c9006e01080170c861af42e981a30c4a007c2de8691057e14f4222843904c2034403c801b0a2a17f417b81230a7200bc5e68432805f02d42ac86b70c6e1fc43e5855d03764cdc0e4401f8042005c2de80d10c861a4435e8657001239cc95587a71da256ac0088015005e006c12e82d502e6174c2228123057e068c3c984790a72166400f80a90e260c7c307881b0afe08a422682b30432213a00dc5b702fa1af400d8021002e16dc97795ab02ea176c929817f025617bc2f6804b0b5601ec191885b035905d6ad586bd0cce4bbc01080170ba6048c1e4844507aa113c72d93b104b2068c15f84790a72129416a8713047614f4025884f0fd2144c2da821503cd006e2db801b02ea05e4130417d8042005c06841798cf206520bac6ad0d7a09740b985d303864a5c0ef41738f4e004c0108017031a23bc0bf94dd0bde05961b28328803716dca0e861d05a217b42f4801b1ce60f5c05e81fd08d20c9205ecc37245d006e2db82d10c3a188c9eb832507220ca439880bd03b6011400d868e82c319f433d415d8f4e00445d040a18d6a0284a30413f8a4604fa089c179251100b60b0802d070e044c55b851d02ba2ac2089c161005a14cc28f811316bd0586016835d155a14cc5a84113805a0e1c089815d82c2288a089c02d070e14cc52584f302e60572016c51502ca05f40ba83bf005a00844dc80a7148e2cfc32385bd0d0202d40608367163e1ae459a8121022500b60ba8515077e0084323802d258d05f60b28ab302eb145461c416189e605840b9c4e3016905962ad852917a1058655780b7156105765af80b716b1056e27580b482af0a6429e8584827b26c40fc89c4804b009409e40a98ca202a20a9c035060503de0e380f6803f16ec2e6401d803a007a09ec01b02e9048e2ec827281d303a4949411b8a920a5208ac693030902d608a8b610ece02d2089c169030502d605a8ab481b31b0c01080d8816b02d40898a48816b2d0401089bb022a2d8408d813d1692054c28a853b0a6e2d3c5ae80b5024629220a9c11518722d8209ec0211376046c26c811516c21b0c22488ef161a4cd4377928d0ac204545b085150a7614dc5a78b5d02d654e4524411b8b7a00844dd811516c210f422a8b48822b045401089ba822b292408a8b65156a11c40034115823616f435e811516822ad400383110ef1046e2de86bd0ab622ac1b482e502862f3c08d8643179a068a08dc11b0a4104ae35e85e50bb6046e30c87d2822b00844dd8439087e48bc5a4411396ca2d0455a802113760584003410ba7e20134298410386421e7a073c5c7088a0612057c58f0b164802052d04f182a44c2026c04d008e01542db81c1009a014c2db825b145201342db804700aa077a049c0a5015e0abc829404782060ca4029804d02060084316802d008e01542f9838b0276494c168800e808f040c0738053008e0154026801500260084016862d04b6024c19e810b0226180c317844f088a1e4c08a8509185e0e8c3fb954b096611e424d411384b6068c2d480bd0651042e61b81028127121c2bd80928207011c02a80110203018c38440e7864a011c02a80110bed02a611e8342814302bc35a4059a9c6005c02c409f8b92171c44194ce810b11e41d6407b8d2e53f2013c63f044a009a001c00309b900fe042915105860ab482b40378fae46a2014c0a1006e451c0148fc11da204041e9904b1d92127c0ec8159078a44dc1cc805d00f600fc2db9107228a03f42c581f30256495438d87230d92))) (q (q (ReplayFast.packedGroup 6 0x6402a9017080640242e7825b0b6e026cab2860301d900f601c805f0b6e00847d08055074e00f402b8015212a01ec014927902ce4f3419b838101421254007807c807b00e402f8fa100aa00841d0803c80bf093c004403d874e16dc93c824f094d00e602285b700723bf401e8011001200548499201015e00341678c7f00921c8c37e8159093204bc0538130807b16dc01c8efd0052093c849821f00c900e608c85b7004200e412782490052559430193b1007a017c05880650092054410f83a711de07ac5c8812a80cb046412780212762017c05880650032032c60a4065816216dc301956504920084ad7819906ea02fc045808d064a17ec1708c0502f5017e0808063274e4a240558164807b40f40ee859d00424ec401e80b1274e040201ec0212762046424f85b7212a126401e83750032129c080857f09fa003c925403da12a3a8401093b10232127c84780ff007a06641e280830c42421201ed0950932046424f8019020212f42bf805f0cae2e8423582fa807316dc0088009082a006401e8ea10da6173c8478039078a421201ec011082a00642018015007a3bfc77a85cf09863be201ec58b0022105402480091ce207bc38f874700ae0464010802901ae0a2c1be803d00b5017e84a8ea11f42069482e403d801a00641e28049065216dc36292a70bb6050c5e7948f01a500362c883a7008a16dc0089273082a00f4083800d24b100f62db800900ae00f40434057801217242db8057074e0f14024805f01b2018c301827d09aa552a02fc057078a4d941d3804907a616dc010801700220eac06c825b0052180c11c879326e60e8c06b810908063bf202bc5b700ae1af49294057802a16dcab28603019207ac031800f0a8d002600880570b6e002476884150031015e02b804080b703ac04b40578b6e00443d380570032018c20a8008802b0054058804d80c601067398132802b16dc130801501be00ce01480b100ca018c2db860302aa1eec02680eb080228da00ac5b70052098412d80b100c60f4c064816701be19b420086ec8023004479385b7008a39f47a0821f0066004479383a7182a09d424a849723ea03247c38f8d126e3c4a008c05f002201049558f1301623e343d380150b6e0b3415d8f671e9a090c19c82a3053e4bdc1b1806a802301047398e7d00223cc402d80b11f1a4aac789803305a6017c1668f67048600a479a821904ca07fc110872c80bf00447988e731cfa017c0338a36802300cc02092ab1e2602c47c684a10f4e004402f815d041e3d3416985e3057631e2020c04100660e9c03184fe80834aac7898f591e6200a410b80411ce639f2020c033092e00a4020805b0c1a1b6437187270f0a0ea42b58589272a3e2c1238f3480cf0864014405f80be3e3403380b11eb1019e0af806680bf017c0228e7d02b23c4c0ba92ab1e4d017e02f8067808a39f202fc05f1e4e05649558f1280bf00cc24a8c1480673dcc0338f130066056408a4033821a3c9c0338f1300663e3424c80491ee60f4c02f8e7c821b3b447b940339ee63b447b980671e2600cc0248f2701623d6401481810e461b841e98e7d27b63df2033cf730c023e340338f73009201542db8f8b0b0e3d9c9558f27059607b439087d508de04347c34033806604561e98e7c80ef1a7c08a403f807e01dc00282c905664152081c12106a60262079cf272126105c848406b84ba040c1b5406781e6006402a85b7022e1804033806b23a1045e8e7860100cd041608281b681e74b5c00c40678be2078202ac0190092019c30080b5022e0f141e992ab03c6015408692d7027616dc09480f3085a493c16080a114bd04a696b83c507a6544401b863523fe3e3420b9200822f04a409d40f98afa01748f8406780920064026c04d2556019c96b807b0496043430183c51872133c5e7407b8b6e096a033c34b00aa046404e924f04921804014821301421bb4554927b0b7e2c7c8468b22809b012c01480b10b6e04341e283252aca0b4c02685fb00f612c40168156809b16dc06987bc809716dc30140498032012c76883d3009a11ac033810d016216dc0f1804905be20746168184809b012c00c80f900aa0eb40338ed101620154a0782b5021a1acc2db811707a612c46fa81730aaa01340bac21f005105ce1368a6481f303e400c4117a5ae1a0a07cc3d31da211aa033c02907a63b44032404d9dfa21ac773404b80323b440268029008a031423585b701621cc4025821f1d223bfc63f871b060203e477c81171daa019c26b404b818a127c2358fa11d4202c484a815906460b4c16f804a809b0064768804d008a0546014821f018a11ac74880b104163bfc16982df18fe0bcc76a404d9f420f4c062846b1d42127c058820b212a0b4c16f81590097499482e4031809607441524019803216dc0318731065100660b99193006200641e694671dda0e6c0ba81591ff2013405885b70c06003c12b815082eb0064a3390d3006241ec1e68eed0b6e02c495085b88063006401483cd1dda05cc8c992ab28ce00c47fc90d302b2086451b417380320f3417b946700e1059e292824924f100c605891e325563fe4ad58f730b6e478415d82cd22c646e40ae824321f2434c02d80310052035c3a640378d52059c0bc919d1eb200dc0ba91a72802173c0b9417982fe173c0bc92d7000905e6019815902f2) (ReplayFast.packedGroup 6 0x43201ac34f026100b619282f70696005c1b1802d1496024459b81210132051cabb8b58805b0d8c00b80b5005a28ec275803b0242138c59a8b33040202dc598402d816a1ac43048029069600d409080cb005a029c0e74035816a00a41a5802d004d00a60de81bf0195009602d8281149d00762db80630cbe011403883c5003a1b0c26985da803b018c0fd816f008a018c32f8071078a002c031865f00e200242db8179006e56ac0b1400b801616dc004801d07a60f146e181db0342031c9698025030a00da00ec5c7003a01140804025818211040af4011810600443df80250042038427492a703aa034422185150a6a03a401a816d06c60452012c02101c2020c0a88153010e004401c834b01ee1dc427480d109c600f43ad946d0eea1c340a281c70f7e0dc421a80b701d200d41ed8c390a2a0124320816b030e13dc051809526c203f408f810501724d22008c08306961ddc008803901ee0382008c75f010e020c070946d06c6050c1478114801716dc05e40038006002c0c28375001a00940378542801700340588003001e0202001c0450692093c124815d00160144001871d002202c42db807f042a00a402c8fc480530f3c014840b0a8901feab48ecc80b3453c873913f21621a843f140118b6e414482783ff2091000e2db8003002241442089044802316dc02c847301622e84008801e80b3048c67580b1002300445d0807e8007048c8988fc3209e3b2c4388159026e02c4107800319d501460058349049e0144091802d014901460168349001601440428045049e05742db8fc3209e452c765858b022205648848ba10b7242ba005c0450692093c124815702ba16dc06680b1015a1c740c2808b0186482423c8051078a0f3c02c80d323fa40548488efb26c6127c00540d3987205e2061c7dd07264a22056c0b1019a01141a4824f0492057426080ad01a61f74944820f04f60ca40ea806d01864d541e4813481a71304056800d155a034c58c8b51065207541b18b4d040e2cba066c0b1005a0114127832903aa0e241b48363027e0ba407d8349098212ec0c2820d03a6063c47683cf043e037410c902e803f033400f914f22663f142649050803f044c00f814c822744d4208914c803f007c89881a52211007e0168411246e441410782d3003d00c63298030804300840894079804201e20a5c021029506160108198824b0084092413d804204f20c1c6530b0903be01080ee824f008409341818ca61ffa0bfc02106a1033e01080ce8187008406140fb804203ea08dc0210235025e010809682fb00840d4417b80424da20bcc021102105d6329855282e70084199407d804201f20b3c02103990596329882682bf0084a85415d80424ec20abc0211cb5053e329814e82ab00844e141538042210a0a8c021107d050e01089dc827700844eb4133804225fa098c021136d04be01089a8825700844c94129804227aa08cc02113d1045e01089e4822b00844f6410f8042279a086c021135d04260108982820f00844e540ff8042270207cc021137d03ce01089d081db00844e240eb80422732074c021140d039e01089fe81c300844c840df8042287206bc0211429034e01089b481a3008450740cb804225ea064c02113910316010897c817f00844e740af80422632055c021131502860108980813700844c74091804226f2043c02113c5020e0108a2080eb00844ef406b8042266a033c02112f10196010899880c300844d2405f8042268a02ec02113c1016e010898480af00844fc405580422682024c021134d010e0108a1e807b008450b4039804227ea01ac021143500ce01089f4803f178c3ce84d6803708fc4174015808a058a006c00d002a005e1b485bf258a006a006c00d0b6e008433c80171ce601d200bc00d01624e9c0a04015801a008400a853b2762482406c9289008a038200ad5ab0b6e1a4401093b1001a1af42db866b049200542e492530e6e068c1e783d50e26040200ac02127624a2400b83290029005e35e80e6802b008400a951f07a60f54048856300110056010807102c60f3c408800880230db417e82cf01d100362db817d0d5a011401080170b6e4ec4124800d00e20144ad781ab0042005c2db83ad10ba18640688060801b004400692888023008400b85b7035500360588062801301140048011001a16dc01095650c060984062846b003e1c1a008c00d002200640108029002a02c4031804500b5007e0f5801e802b16dc3019565001a00540f5801f00c500560148033002a0026ad58008806700340174019805e0b9200ac00d05ca004414886ec802300342db834900120982006c5b700be004400c80f30032003400a4019802200d401c82490032104487e859d0086017c02281350312305405a84790c0e47fc90b8032807300a42db91fd005a087c0228efc806b0064008805f0b6e043c84940198022017c0248015005a424200ac5b700320f4c02a8049002200b48fe90151df60f142c5815901f100460088045007216dc01080151d2201541d084c6802b00440228021002a11e490480192762396c08080b1240e032a00ac03d002200a410f8035049200e42db8021182a006402a8051274e56bc80b859507d23ecc1e285412012054c2ce80b52006404c38d81890bfe01742628466802300f401c805f0b6e004402b8015001a)) (q (ReplayFast.packedGroup 5 0x104130800d01e60d6c0719063257e084485d4011800200ba003c00100320054002c00518322c2a002c12f0b6e11540088b04800300140038aff004e00940038005000200841b48b22804f001c0028aa8804b001c002802106c62c4a000c007016a00140008a3709d61d9c58f400182d218fc01281bf000e02d435885b701660a0c51e84eb024e115459c85c300022c9405d80b50d621d8401d937b0c4e0a3408e8034804b001c00286a6800f00140108363000e0094140813309d61ba402884e3027500960028021000e2934271802516dd008600286ec802310f42278008800b00440108005050200943b382ec804b01141b19577064a197c020816280430014008801586520a7432f8041002900460028047002202fc18a802101e61ac4012836301da52ec3b887ed004e03c407f4027817e0c5407980ed0d6252ec3b883290eaa031409084e303260bfc08d402581e60d2c0144021800a005c1b38021065202fc32280c909c60312010c0bf062a005c07686b929761db43b0836702aa00342db834b064a03fc147802a8023001413f802500220d8c1b380388023001413f8025004e0c5402385b7069600841928011002e003408b8075027a0a3c16b87590ec600ae198822b0082096a010c00504fe0094010805b002e0382010c005005609fc01280270042005c1948645024a059c02c84df024d00860bf87670041009e02b801701050096002827f008e009402b83630136009c06b84e10ece037a013c09b037a0484094865700a2033c9ae957700b90096002827f008e0d2c0198025024206f4271811b06c6043c2998026804b001413f80250156137c3b380ae807718fc1b9876100d2099c9944033800a00cc012836302121b6cabb80a08067001418a804709d600ec02483630652035409380b700650126023865706d60124028c4f124f5012632b81bd024213ac1a5811901de009a023c00502e209fc0a5836302e209fc0a580170092018403586db00ca019c271957700a900a60aa863f02d20314358860909d600ec0bb80eb020e138c03980b7019100160028029005b2a9c5558283025500a60028a2302b61d9c5594005816a0d2c0168005002e49ec1b180470052291c44084e30c8a2d52014c0b50c1200a435b84eb0a56032c51d861101b6073a023c0b5149602444098b370a32040c59581470c8a2d62002c0b5000a049c2758096801711140054005816a00b4028805906d6025c188812109c6001401a804727fa042c0a7883d0a0652ac0c140598b6e00340b2853b031a0c441e7813880a301f405a84e9012d00b60168328807b2d0c5878283012100de5968b030506) (q (ReplayFast.packedGroup 4 0x10a002c011000e0f3c00185b7000a077a008c007000616dc00880f50002117a008c00b0012001c00185b7103e057c21e801a800f002c003400d8876110426f80e6800f001c3c9800300f5001e003809f009a1e4c13485772b060b9c19486c50461001e0268ed1004600043d3801300a6533c1f5800d002e1a749eb844f001e2e44003400d86520132003c0030b6e001a001c045001a000c017400d828200140088185011e022c1c9808d02ba1c74006809d079e4a24005800902ea4ff4020866302c620d493d817880234824008800d002a113c2a34015800a16dc88d8311000a16dc008812d01520d84027944f02ae057400686c5071a0d8c1198093040a007a008c07100ee012c00881eb02ba4a22008c01d00d9001e09f8506800b018c000c01100820004002800705020b941418b150b6e005429e8261159e096400c8089030200847a480310416011403c8070804350741a28845007d00560008005000e0a042db825904560b9400c803d006e0524016400780020b940228007003205f400a8001012e0d240b04015800216dc00a40198b6e0004006801580820982003c00504fe001c02b805b002a049c2718167089e007200ac007000a09fc02d84eb00ad001e00082e4800b00040028007017e004417280ed063603e417280ed0b6e) (ReplayFast.packedGroup 2 0x5000e000c2db80b1000249e400783c9064a4d540c840018016001417b8007000616dc76883cf078a096c13080090096117c115834b0002172407a80e511de036413e823729b21abc0bc817302f613541428383001a017c3b68119066a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30618 : (runProg 6 (evenMask 217) (s30618,get4 s30618 0) p30618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h38 h44 h76 h78 h86 h88 h90 h100 h102 h108 h116 h120
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u100 Z2679 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2685 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2690 100) 116) 120)
  have u84 := (R u120 (R u116 (R u100 Z2692 100) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,Z7136,(R u1 Z3 1)⟩,⟨Z939,Z4878,Z7832,Z939⟩,⟨(R u38 Z1933 38),Z5823,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2971,Z6539,Z2971,Z2971⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4148 u78 78),Z7255,(R (R Z188 u76 76) u84 84)⟩,⟨Z1188,(R (R Z5010 u76 76) u124 124),Z1188,Z1188⟩,⟨(R u44 Z2140 44),Z6031,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3227,Z6729,Z3227,Z3227⟩⟩,⟨⟨(R u1 Z420 1),Z4456,(R Z7489 u88 88),(R u1 Z420 1)⟩,⟨Z1399,(R Z5209 u84 84),Z1399,Z1399⟩,⟨Z2328,Z6163,Z2328,Z2328⟩,⟨Z3433,Z6872,Z3433,Z3433⟩⟩,⟨⟨Z690,(R Z4738 u76 76),Z7628,Z690⟩,⟨Z1627,Z5463,Z1627,Z1627⟩,⟨(R u113 Z2537 113),Z6342,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3637,Z7012,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4002,Z7169,(R u65 Z27 65)⟩,⟨Z984,(R Z4903 u124 124),Z984,Z984⟩,⟨Z2002,Z5849,Z2002,Z2002⟩,⟨(R (R Z3016 u90 90) u114 114),Z6568,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u38 Z251 38),(R Z4210 u84 84),Z7305,(R u38 Z251 38)⟩,⟨(R Z1283 u90 90),(R Z5047 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2156,Z6064,Z2156,Z2156⟩,⟨(R u127 Z3255 127),Z6757,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z471,Z4522,(R Z7512 u88 88),Z471⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5233 u84 84) u90 90) u124 124),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2358,Z6195,Z2358,Z2358⟩,⟨Z3493,Z6907,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z744 79),(R Z4762 u78 78),Z7660,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5525 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),(R Z6394 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3688,Z7046,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4046,(R Z7203 u88 88),(R u1 Z44 1)⟩,⟨Z1075,(R (R Z4930 u76 76) u84 84),Z1075,Z1075⟩,⟨(R u38 Z2045 38),Z5959,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u63 Z3140 63),Z6624,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4344,Z7336,(R u79 Z334 79)⟩,⟨Z1301,(R (R Z5102 u78 78) u90 90),Z1301,Z1301⟩,⟨(R Z2188 u108 108),Z6100,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3294 127),(R Z6794 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4634,(R Z7546 u88 88),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1494,(R (R Z5266 u84 84) u124 124),Z1494,Z1494⟩,⟨(R Z2397 u78 78),Z6228,(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨Z3524,(R Z6952 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),Z4800,Z7696,(R u15 Z761 15)⟩,⟨(R Z1817 u115 115),(R (R Z5579 u90 90) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u63 Z2824 63),Z6442,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3756,(R Z7088 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4104 u76 76),Z7226,(R u65 Z115 65)⟩,⟨(R (R u86 Z1128 86) u88 88),(R (R Z4975 u76 76) u90 90),(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2109,Z5995,Z2109,Z2109⟩,⟨Z3200,Z6695,Z3200,Z3200⟩⟩,⟨⟨Z377,(R Z4392 u90 90),Z7393,Z377⟩,⟨Z1370,(R Z5165 u78 78),Z1370,Z1370⟩,⟨(R u44 Z2249 44),Z6131,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3357,Z6822,Z3357,Z3357⟩⟩,⟨⟨Z586,(R Z4688 u124 124),Z7589,Z586⟩,⟨(R Z1526 u22 22),(R (R Z5308 u84 84) u124 124),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2501 u108 108),Z6287,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3589,Z6982,Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4836 u124 124),Z7752,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1911,Z5725,Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z6492,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3842,Z7112,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3885,Z7145,(R u1 Z8 1)⟩,⟨(R Z964 u84 84),Z4883,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1937 38),Z5828,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2978,Z6544,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z213 1),(R Z4170 u78 78),Z7265,(R u1 Z213 1)⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5031 u76 76),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2144,Z6036,Z2144,Z2144⟩,⟨(R u63 Z3234 63),Z6735,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4470,(R Z7497 u88 88),(R u65 Z437 65)⟩,⟨Z1403,(R Z5216 u84 84),Z1403,Z1403⟩,⟨Z2339,Z6170,Z2339,Z2339⟩,⟨Z3454,(R Z6887 u88 88),Z3454,Z3454⟩⟩,⟨⟨Z695,(R Z4744 u76 76),Z7636,Z695⟩,⟨Z1644,Z5490,Z1644,Z1644⟩,⟨(R u49 Z2547 49),(R Z6354 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3644,Z7018,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4018,Z7176,(R u65 Z31 65)⟩,⟨(R Z996 u52 52),(R (R Z4913 u76 76) u78 78),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z2015,(R Z5858 u124 124),Z2015,Z2015⟩,⟨(R u63 Z3025 63),Z6587,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4238 u84 84),(R Z7310 u88 88),(R Z268 u22 22)⟩,⟨Z1289,(R (R (R Z5059 u78 78) u84 84) u90 90),Z1289,Z1289⟩,⟨Z2170,Z6072,Z2170,Z2170⟩,⟨(R u127 Z3260 127),Z6763,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z478,Z4534,(R Z7518 u88 88),Z478⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z5245 u84 84) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u38 Z2363 38),Z6200,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3500,Z6911,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z748 79),(R Z4769 u84 84),Z7671,(R u79 Z748 79)⟩,⟨(R Z1736 u36 36),(R Z5535 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2739 113),Z6404,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3704,(R Z7054 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4062 u76 76),(R Z7207 u88 88),(R u65 Z64 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u120 Z2064 120),Z5963,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u127 Z3154 127),Z6639,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4356,Z7345,(R u79 Z343 79)⟩,⟨Z1305,(R (R Z5111 u78 78) u90 90),Z1305,Z1305⟩,⟨(R u44 Z2198 44),Z6108,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3317,(R Z6799 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z550 79),Z4646,(R Z7555 u88 88),(R u79 Z550 79)⟩,⟨Z1499,(R (R Z5290 u84 84) u124 124),Z1499,Z1499⟩,⟨Z2401,(R Z6238 u88 88),Z2401,Z2401⟩,⟨Z3553,Z6960,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z765 15),Z4807,Z7710,(R u15 Z765 15)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5606 u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6450,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,⟨Z3761,Z7095,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4116 u76 76) u124 124),Z7230,(R u65 Z127 65)⟩,⟨Z1142,(R Z4984 u76 76),Z1142,Z1142⟩,⟨Z2115,Z6003,Z2115,Z2115⟩,⟨Z3210,Z6710,Z3210,Z3210⟩⟩,⟨⟨Z383,(R Z4402 u90 90),Z7411,Z383⟩,⟨Z1377,(R (R Z5170 u78 78) u124 124),Z1377,Z1377⟩,⟨(R u44 Z2258 44),Z6136,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3376,Z6837,Z3376,Z3376⟩⟩,⟨⟨(R u15 Z621 15),Z4696,Z7595,(R u15 Z621 15)⟩,⟨(R u86 Z1541 86),(R Z5419 u90 90),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2505 u108 108),Z6292,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3601,Z6986,Z3601,Z3601⟩⟩,⟨⟨Z864,Z4845,Z7758,Z864⟩,⟨(R Z1919 u102 102),(R Z5730 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2940 113),Z6507,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3858,Z7118,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3974 u76 76),Z7151,(R u65 Z19 65)⟩,⟨Z971,Z4889,Z971,Z971⟩,⟨(R u38 Z1941 38),Z5834,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2984,Z6554,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z227 65),(R Z4176 u78 78),Z7274,(R u65 Z227 65)⟩,⟨Z1247,(R Z5036 u76 76),Z1247,Z1247⟩,⟨(R u44 Z2148 44),(R Z6048 u88 88),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3247 63),Z6741,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4488,(R Z7502 u88 88),(R u65 Z447 65)⟩,⟨Z1407,(R (R Z5222 u84 84) u90 90),Z1407,Z1407⟩,⟨Z2345,(R Z6178 u88 88),Z2345,Z2345⟩,⟨Z3460,Z6893,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z730 15),(R Z4750 u76 76),Z7644,(R u15 Z730 15)⟩,⟨(R Z1656 u88 88),Z5499,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2551 49),(R Z6362 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3651,Z7036,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4026,Z7184,(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),(R (R (R Z4919 u76 76) u78 78) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2025,Z5865,Z2025,Z2025⟩,⟨(R (R Z3068 u115 115) u124 124),Z6600,(R (R Z3068 u115 115) u124 124),(R (R Z3068 u115 115) u124 124)⟩⟩,⟨⟨Z300,(R Z4252 u84 84),(R Z7318 u88 88),Z300⟩,⟨Z1293,(R (R Z5068 u78 78) u84 84),Z1293,Z1293⟩,⟨Z2180,Z6079,Z2180,Z2180⟩,⟨(R u63 Z3265 63),Z6768,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z483,(R Z4548 u124 124),(R Z7527 u88 88),Z483⟩,⟨Z1468,(R Z5252 u84 84),Z1468,Z1468⟩,⟨Z2367,Z6207,Z2367,Z2367⟩,⟨Z3508,Z6925,Z3508,Z3508⟩⟩,⟨⟨(R u79 Z752 79),(R Z4773 u84 84),Z7677,(R u79 Z752 79)⟩,⟨Z1782,(R (R Z5564 u90 90) u124 124),Z1782,Z1782⟩,⟨Z2750,Z6411,Z2750,Z2750⟩,⟨Z3729,Z7067,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u76 76),(R Z7213 u88 88),(R u65 Z68 65)⟩,⟨(R u86 Z1120 86),(R Z4959 u76 76),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u100 Z2074 100),(R Z5976 u88 88),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 Z3165 127),Z6651,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z353,Z4368,Z7354,Z353⟩,⟨Z1311,(R Z5127 u78 78),Z1311,Z1311⟩,⟨(R Z2237 u108 108),(R Z6116 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3324,Z6807,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z557 79),Z4658,Z7567,(R u79 Z557 79)⟩,⟨Z1504,(R Z5297 u84 84),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6246,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3560,Z6970,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z792 79),Z4812,Z7717,(R u79 Z792 79)⟩,⟨(R u100 Z1857 100),Z5643,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u120 (R u116 Z2886 116) 120),Z6456,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩,⟨Z3765,Z7100,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z141,(R Z4130 u78 78),Z7237,Z141⟩,⟨Z1167,(R Z4995 u76 76),Z1167,Z1167⟩,⟨Z2131,Z6015,Z2131,Z2131⟩,⟨Z3216,Z6714,Z3216,Z3216⟩⟩,⟨⟨(R Z400 u88 88),(R Z4418 u90 90),Z7424,(R Z400 u88 88)⟩,⟨Z1390,(R Z5178 u78 78),Z1390,Z1390⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6143,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3395,Z6847,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z657 79),(R Z4716 u124 124),Z7604,(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5429 u90 90) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2513 49),Z6300,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3616,Z6993,Z3616,Z3616⟩⟩,⟨⟨Z888,Z4852,Z7778,Z888⟩,⟨(R u38 Z1925 38),(R Z5741 u124 124),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2952 113),Z6526,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3863,Z7124,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3982 u84 84),Z7157,(R u65 Z23 65)⟩,⟨Z976,Z4894,Z976,Z976⟩,⟨Z1977,(R Z5841 u124 124),Z1977,Z1977⟩,⟨Z2997,Z6563,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z238 65),(R Z4194 u84 84),Z7282,(R u65 Z238 65)⟩,⟨Z1274,(R Z5042 u76 76),Z1274,Z1274⟩,⟨(R u44 Z2152 44),Z6056,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3251 127),(R Z6750 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z459,Z4500,(R Z7506 u88 88),Z459⟩,⟨Z1411,(R (R Z5228 u84 84) u90 90),Z1411,Z1411⟩,⟨Z2351,Z6188,Z2351,Z2351⟩,⟨Z3467,Z6901,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z739 15),(R Z4755 u78 78),Z7650,(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5510 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R Z6374 u88 88),Z2700,Z2700⟩,⟨Z3680,Z7041,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4036,Z7190,(R u1 Z40 1)⟩,⟨(R u86 Z1052 86),(R (R Z4924 u76 76) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2030,Z5951,Z2030,Z2030⟩,⟨Z3124,Z6615,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z318 15),Z4326,Z7330,(R u15 Z318 15)⟩,⟨Z1297,(R (R Z5088 u78 78) u90 90),Z1297,Z1297⟩,⟨(R Z2184 u108 108),Z6095,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3271 63),Z6777,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4624,(R Z7537 u88 88),(R (R Z507 u76 76) u78 78)⟩,⟨Z1479,(R Z5260 u84 84),Z1479,Z1479⟩,⟨Z2380,Z6212,Z2380,Z2380⟩,⟨Z3517,(R Z6947 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),(R Z4780 u84 84),Z7690,(R u79 Z757 79)⟩,⟨(R Z1789 u36 36),(R Z5573 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u120 (R u86 Z2783 86) 120),Z6423,(R u120 (R u86 Z2783 86) 120),(R u120 (R u86 Z2783 86) 120)⟩,⟨Z3737,(R Z7082 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z88,(R Z4094 u76 76),Z7217,Z88⟩,⟨(R (R u86 Z1124 86) u88 88),(R (R Z4966 u76 76) u90 90),(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2104,Z5986,Z2104,Z2104⟩,⟨Z3194,Z6667,Z3194,Z3194⟩⟩,⟨⟨Z366,(R Z4376 u90 90),Z7373,Z366⟩,⟨Z1364,(R Z5141 u78 78),Z1364,Z1364⟩,⟨(R u44 Z2243 44),Z6124,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3351,Z6817,Z3351,Z3351⟩⟩,⟨⟨(R u44 Z580 44),Z4676,Z7581,(R u44 Z580 44)⟩,⟨Z1512,(R Z5302 u84 84),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6260,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3574,Z6975,Z3574,Z3574⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4822 u90 90),Z7744,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1871,Z5683,Z1871,Z1871⟩,⟨(R u120 (R u116 Z2902 116) 120),Z6472,(R u120 (R u116 Z2902 116) 120),(R u120 (R u116 Z2902 116) 120)⟩,⟨Z3813,Z7108,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4140 u78 78),Z7249,(R Z164 u36 36)⟩,⟨(R Z1177 u88 88),(R Z5005 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2136,Z6026,Z2136,Z2136⟩,⟨Z3222,Z6721,Z3222,Z3222⟩⟩,⟨⟨(R Z405 u88 88),Z4426,Z7446,(R Z405 u88 88)⟩,⟨Z1395,(R Z5186 u78 78),Z1395,Z1395⟩,⟨Z2318,Z6148,Z2318,Z2318⟩,⟨Z3415,Z6863,Z3415,Z3415⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4733 u76 76) u78 78),Z7616,(R Z669 u78 78)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5457,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),Z6310,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3620,Z6999,Z3620,Z3620⟩⟩,⟨⟨Z922,(R Z4857 u124 124),Z7817,Z922⟩,⟨(R u38 Z1929 38),Z5817,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2958 113),Z6534,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3874,Z7130,Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,Z7138,(R u1 Z4 1)⟩,⟨Z940,Z4879,Z7839,Z940⟩,⟨(R u38 Z1934 38),Z5824,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2972,Z6540,Z2972,Z2972⟩⟩,⟨⟨Z194,(R Z4158 u78 78),Z7256,Z194⟩,⟨Z1190,(R Z5011 u76 76),Z1190,Z1190⟩,⟨Z2141,Z6032,Z2141,Z2141⟩,⟨Z3228,Z6731,Z3228,Z3228⟩⟩,⟨⟨(R u1 Z424 1),(R Z4464 u124 124),(R Z7490 u88 88),(R u1 Z424 1)⟩,⟨Z1400,(R Z5210 u84 84),Z1400,Z1400⟩,⟨Z2329,Z6166,Z2329,Z2329⟩,⟨Z3434,Z6879,Z3434,Z3434⟩⟩,⟨⟨Z692,(R Z4739 u76 76),Z7632,Z692⟩,⟨Z1629,Z5481,Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6347,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3639,Z7014,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4004,Z7172,(R u65 Z28 65)⟩,⟨Z987,(R (R (R Z4904 u76 76) u78 78) u84 84),Z987,Z987⟩,⟨Z2004,Z5853,Z2004,Z2004⟩,⟨(R (R (R Z3017 u90 90) u114 114) u124 124),Z6571,(R (R (R Z3017 u90 90) u114 114) u124 124),(R (R (R Z3017 u90 90) u114 114) u124 124)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4212 u84 84),(R Z7307 u88 88),(R u38 Z256 38)⟩,⟨(R Z1285 u90 90),(R (R Z5052 u76 76) u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2167,Z6067,Z2167,Z2167⟩,⟨(R u127 Z3257 127),Z6758,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z472,Z4524,(R Z7513 u88 88),Z472⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5234 u84 84) u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u38 Z2359 38),Z6196,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3495,Z6908,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z745 79),(R Z4764 u78 78),Z7665,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5528 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),(R Z6395 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3697,Z7047,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4047,(R Z7204 u88 88),(R u1 Z45 1)⟩,⟨(R u86 Z1107 86),(R (R Z4931 u76 76) u84 84),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u100 Z2061 100),Z5960,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u127 Z3151 127),Z6627,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4346,Z7341,(R u79 Z335 79)⟩,⟨Z1302,(R (R Z5103 u78 78) u90 90),Z1302,Z1302⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z6795 u88 88),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨Z512,Z4636,(R Z7548 u88 88),Z512⟩,⟨Z1495,(R Z5267 u84 84),Z1495,Z1495⟩,⟨(R (R Z2398 u78 78) u102 102),Z6230,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3525,(R Z6955 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z762 15),Z4801,Z7697,(R u15 Z762 15)⟩,⟨(R u100 Z1845 100),(R (R Z5582 u90 90) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2826 63),Z6446,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R Z7091 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4106 u76 76),Z7227,(R u65 Z116 65)⟩,⟨Z1129,(R (R (R Z4977 u76 76) u90 90) u124 124),Z1129,Z1129⟩,⟨Z2110,Z5996,Z2110,Z2110⟩,⟨Z3201,Z6696,Z3201,Z3201⟩⟩,⟨⟨Z378,(R Z4396 u90 90),Z7397,Z378⟩,⟨Z1371,(R Z5166 u78 78),Z1371,Z1371⟩,⟨(R u44 Z2252 44),Z6132,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3359,Z6827,Z3359,Z3359⟩⟩,⟨⟨Z618,Z4690,Z7590,Z618⟩,⟨(R u86 Z1528 86),(R Z5309 u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R Z2502 u108 108),Z6288,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3591,Z6983,Z3591,Z3591⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4837,Z7753,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,Z5726,Z1912,Z1912⟩,⟨(R u49 Z2921 49),Z6494,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3847,Z7114,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3919 u90 90),Z7146,(R u1 Z9 1)⟩,⟨(R (R Z965 u84 84) u115 115),Z4885,(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨(R u38 Z1938 38),(R Z5830 u124 124),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2981,Z6546,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z221 65),(R Z4172 u78 78),Z7268,(R u65 Z221 65)⟩,⟨(R (R Z1208 u22 22) u56 56),(R Z5032 u76 76),(R (R Z1208 u22 22) u56 56),(R (R Z1208 u22 22) u56 56)⟩,⟨Z2145,Z6040,Z2145,Z2145⟩,⟨(R u63 Z3235 63),Z6736,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R Z7499 u88 88),(R u65 Z440 65)⟩,⟨Z1404,(R Z5218 u84 84),Z1404,Z1404⟩,⟨Z2342,Z6171,Z2342,Z2342⟩,⟨Z3455,Z6889,Z3455,Z3455⟩⟩,⟨⟨Z696,(R Z4745 u76 76),Z7641,Z696⟩,⟨Z1645,(R Z5492 u124 124),Z1645,Z1645⟩,⟨(R u49 Z2548 49),(R Z6356 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3645,Z7020,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4020,Z7177,(R u65 Z32 65)⟩,⟨Z1023,(R (R Z4914 u76 76) u78 78),Z1023,Z1023⟩,⟨Z2016,Z5859,Z2016,Z2016⟩,⟨(R u127 Z3056 127),Z6588,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4246 u84 84) u124 124),(R Z7311 u88 88),(R u86 Z276 86)⟩,⟨Z1290,(R (R Z5062 u78 78) u84 84),Z1290,Z1290⟩,⟨Z2171,Z6075,Z2171,Z2171⟩,⟨(R u127 Z3261 127),(R Z6765 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z480,Z4536,(R Z7520 u88 88),Z480⟩,⟨Z1447,(R Z5246 u84 84),Z1447,Z1447⟩,⟨Z2364,Z6202,Z2364,Z2364⟩,⟨Z3501,Z6915,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4770 u84 84) u90 90),Z7672,(R u79 Z749 79)⟩,⟨(R u100 Z1753 100),(R (R Z5540 u90 90) u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2743 113),Z6406,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,Z7056,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4066 u76 76) u90 90),(R Z7208 u88 88),(R u65 Z65 65)⟩,⟨(R u86 Z1111 86),(R (R Z4936 u76 76) u84 84),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2065,Z5964,Z2065,Z2065⟩,⟨(R u127 Z3162 127),Z6640,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4362 u124 124),Z7346,(R u79 Z344 79)⟩,⟨Z1306,(R (R (R Z5113 u78 78) u90 90) u124 124),Z1306,Z1306⟩,⟨Z2229,Z6110,Z2229,Z2229⟩,⟨Z3318,(R Z6802 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z551 79),Z4648,(R Z7562 u88 88),(R u79 Z551 79)⟩,⟨Z1500,(R Z5292 u84 84),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6239 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3555,Z6961,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z766 15),Z4808,Z7711,(R u15 Z766 15)⟩,⟨(R u100 Z1851 100),Z5628,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z2846 127),Z6452,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3762,Z7096,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4118 u76 76),Z7231,(R u65 Z128 65)⟩,⟨Z1150,(R Z4987 u76 76),Z1150,Z1150⟩,⟨Z2116,Z6004,Z2116,Z2116⟩,⟨Z3213,Z6711,Z3213,Z3213⟩⟩,⟨⟨Z390,(R (R Z4414 u90 90) u124 124),Z7413,Z390⟩,⟨Z1382,(R Z5172 u78 78),Z1382,Z1382⟩,⟨(R u44 Z2261 44),Z6138,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3378,Z6840,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z622 15),(R Z4704 u124 124),Z7596,(R u15 Z622 15)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5420 u90 90),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u49 Z2509 49),(R Z6294 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3613,Z6990,Z3613,Z3613⟩⟩,⟨⟨(R Z885 u22 22),(R Z4847 u124 124),Z7764,(R Z885 u22 22)⟩,⟨(R Z1920 u102 102),Z5732,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2943 113),Z6511,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3859,Z7120,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3976 u76 76),Z7152,(R u65 Z20 65)⟩,⟨Z972,Z4890,Z972,Z972⟩,⟨(R u38 Z1942 38),(R Z5837 u124 124),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2986,Z6555,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4184 u78 78) u124 124),Z7276,(R u65 Z232 65)⟩,⟨Z1248,(R Z5038 u76 76),Z1248,Z1248⟩,⟨(R u44 Z2149 44),Z6050,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3248 127),Z6746,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4492,(R Z7503 u88 88),(R u65 Z449 65)⟩,⟨Z1408,(R (R Z5223 u84 84) u90 90),Z1408,Z1408⟩,⟨Z2347,(R Z6180 u88 88),Z2347,Z2347⟩,⟨Z3462,Z6894,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4751 u78 78) u84 84),Z7645,(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),(R Z5504 u124 124),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2606 49),(R Z6363 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3661,Z7037,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4028,Z7186,(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R Z4920 u76 76) u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2027,Z5890,Z2027,Z2027⟩,⟨(R u44 Z3083 44),Z6603,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4314 u90 90),(R Z7319 u88 88),(R u15 Z308 15)⟩,⟨Z1294,(R (R Z5069 u78 78) u84 84),Z1294,Z1294⟩,⟨Z2181,Z6087,Z2181,Z2181⟩,⟨(R u63 Z3267 63),Z6769,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z484,Z4550,(R Z7529 u88 88),Z484⟩,⟨Z1470,(R Z5253 u84 84),Z1470,Z1470⟩,⟨(R u38 Z2368 38),Z6208,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3509,Z6930,Z3509,Z3509⟩⟩,⟨⟨(R u79 Z753 79),(R Z4776 u84 84),Z7683,(R u79 Z753 79)⟩,⟨(R Z1786 u36 36),(R Z5566 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,Z6412,Z2753,Z2753⟩,⟨Z3730,Z7075,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4080 u76 76),(R Z7214 u88 88),(R u65 Z69 65)⟩,⟨(R u86 Z1121 86),(R Z4960 u76 76),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u120 (R u100 Z2075 100) 120),Z5980,(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨(R u127 Z3166 127),Z6652,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z356,(R Z4370 u90 90),Z7355,Z356⟩,⟨Z1341,(R Z5134 u78 78),Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6118,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3325,Z6808,Z3325,Z3325⟩⟩,⟨⟨Z568,Z4660,Z7571,Z568⟩,⟨Z1506,(R Z5298 u84 84),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6248,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3561,Z6972,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z793 79),(R Z4815 u90 90),Z7728,(R u79 Z793 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5659,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u120 (R u116 Z2891 116) 120),Z6460,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩,⟨Z3773,Z7101,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4134 u78 78) u90 90),Z7238,Z158⟩,⟨Z1168,(R (R Z5000 u76 76) u124 124),Z1168,Z1168⟩,⟨Z2133,Z6016,Z2133,Z2133⟩,⟨Z3219,Z6715,Z3219,Z3219⟩⟩,⟨⟨(R Z402 u88 88),(R Z4420 u90 90),Z7426,(R Z402 u88 88)⟩,⟨Z1392,(R Z5179 u78 78),Z1392,Z1392⟩,⟨Z2295,Z6144,Z2295,Z2295⟩,⟨Z3397,Z6854,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z658 79),Z4718,Z7605,(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5430 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2514 49),Z6302,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3617,Z6994,Z3617,Z3617⟩⟩,⟨⟨(R Z889 u22 22),Z4853,Z7799,(R Z889 u22 22)⟩,⟨(R u38 Z1926 38),(R Z5748 u124 124),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2953 113),Z6530,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3866,Z7126,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3994 u90 90),Z7159,(R u65 Z24 65)⟩,⟨Z978,Z4897,Z978,Z978⟩,⟨Z1978,Z5842,Z1978,Z1978⟩,⟨(R (R Z3012 u114 114) u124 124),Z6564,(R (R Z3012 u114 114) u124 124),(R (R Z3012 u114 114) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4198 u84 84) u90 90),Z7288,(R u65 Z239 65)⟩,⟨Z1277,(R Z5043 u76 76),Z1277,Z1277⟩,⟨Z2153,Z6058,Z2153,Z2153⟩,⟨(R u127 Z3252 127),Z6751,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z460,(R Z4508 u124 124),(R Z7508 u88 88),Z460⟩,⟨Z1412,(R (R Z5229 u84 84) u90 90),Z1412,Z1412⟩,⟨Z2352,Z6190,Z2352,Z2352⟩,⟨Z3488,(R Z6903 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),(R Z4756 u78 78),Z7651,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5514 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6376 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3682,Z7042,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4042 u124 124),Z7191,(R u1 Z41 1)⟩,⟨(R u86 Z1053 86),(R (R Z4925 u76 76) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u38 Z2032 38),Z5954,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u63 Z3125 63),Z6616,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4328,Z7332,(R u15 Z320 15)⟩,⟨Z1298,(R Z5090 u78 78),Z1298,Z1298⟩,⟨(R Z2185 u108 108),Z6096,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3274 63),(R Z6779 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4626,(R Z7539 u88 88),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1480,(R Z5261 u84 84),Z1480,Z1480⟩,⟨Z2386,Z6220,Z2386,Z2386⟩,⟨Z3519,(R Z6948 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z758,(R (R Z4782 u84 84) u124 124),Z7691,Z758⟩,⟨(R u100 Z1796 100),(R (R Z5575 u90 90) u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u86 Z2788 86),Z6428,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3738,(R Z7083 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4096 u76 76),Z7218,(R u1 Z91 1)⟩,⟨(R (R u86 Z1125 86) u88 88),(R (R Z4968 u76 76) u90 90),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2105,Z5990,Z2105,Z2105⟩,⟨Z3195,Z6670,Z3195,Z3195⟩⟩,⟨⟨Z369,(R Z4378 u90 90),Z7375,Z369⟩,⟨Z1366,(R Z5144 u78 78),Z1366,Z1366⟩,⟨(R u44 Z2245 44),Z6126,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3352,Z6818,Z3352,Z3352⟩⟩,⟨⟨(R u44 Z581 44),Z4678,Z7586,(R u44 Z581 44)⟩,⟨Z1513,(R Z5303 u84 84),Z1513,Z1513⟩,⟨Z2454,Z6270,Z2454,Z2454⟩,⟨Z3575,Z6976,Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4824 u90 90) u124 124),Z7746,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1873 38),Z5694,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 (R Z2909 u88 88) 120),Z6486,(R u120 (R Z2909 u88 88) 120),(R u120 (R Z2909 u88 88) 120)⟩,⟨Z3817,Z7109,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4142 u78 78),Z7250,(R Z165 u36 36)⟩,⟨(R Z1179 u88 88),(R Z5006 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2137 44),Z6027,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3223,Z6723,Z3223,Z3223⟩⟩,⟨⟨Z406,Z4428,Z7451,Z406⟩,⟨Z1396,(R Z5189 u78 78),Z1396,Z1396⟩,⟨Z2319,Z6154,Z2319,Z2319⟩,⟨Z3417,Z6865,Z3417,Z3417⟩⟩,⟨⟨Z676,(R (R Z4734 u76 76) u84 84),Z7617,Z676⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5458,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6311,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3632,Z7000,Z3632,Z3632⟩⟩,⟨⟨Z934,Z4858,Z7819,Z934⟩,⟨(R u38 Z1930 38),Z5818,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2961,Z6535,Z2961,Z2961⟩,⟨Z3875,Z7131,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,Z7143,(R u1 Z5 1)⟩,⟨Z941,(R Z4881 u124 124),Z941,Z941⟩,⟨(R u38 Z1935 38),(R Z5826 u124 124),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2976,Z6542,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z200 1),(R Z4164 u78 78),Z7258,(R u1 Z200 1)⟩,⟨Z1199,(R Z5029 u76 76),Z1199,Z1199⟩,⟨Z2142,Z6034,Z2142,Z2142⟩,⟨Z3229,Z6732,Z3229,Z3229⟩⟩,⟨⟨(R u1 Z426 1),Z4466,(R Z7491 u88 88),(R u1 Z426 1)⟩,⟨Z1401,(R Z5214 u84 84),Z1401,Z1401⟩,⟨Z2330,Z6167,Z2330,Z2330⟩,⟨Z3451,Z6883,Z3451,Z3451⟩⟩,⟨⟨Z693,(R Z4740 u76 76),Z7633,Z693⟩,⟨Z1630,Z5483,Z1630,Z1630⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),(R Z6350 u88 88),(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3641,Z7015,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4006,(R Z7174 u88 88),(R u65 Z29 65)⟩,⟨Z991,(R (R Z4909 u76 76) u78 78),Z991,Z991⟩,⟨Z2006,(R Z5855 u124 124),Z2006,Z2006⟩,⟨Z3018,Z6575,Z3018,Z3018⟩⟩,⟨⟨Z258,(R Z4232 u84 84),(R Z7308 u88 88),Z258⟩,⟨(R Z1286 u90 90),(R (R Z5056 u76 76) u124 124),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2168,Z6070,Z2168,Z2168⟩,⟨(R u127 Z3258 127),Z6760,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z475,Z4528,(R Z7514 u88 88),Z475⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z5236 u84 84),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2361,Z6198,Z2361,Z2361⟩,⟨Z3496,Z6909,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4766 u78 78) u124 124),Z7667,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5530 u90 90) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6399 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3699,Z7049,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4048,(R Z7205 u88 88),(R u65 Z62 65)⟩,⟨(R u86 Z1108 86),(R (R Z4932 u76 76) u84 84),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u120 (R u100 Z2062 100) 120),Z5961,(R u120 (R u100 Z2062 100) 120),(R u120 (R u100 Z2062 100) 120)⟩,⟨(R u127 Z3152 127),Z6628,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4350,Z7342,(R u79 Z340 79)⟩,⟨Z1303,(R (R Z5104 u78 78) u90 90),Z1303,Z1303⟩,⟨(R u44 Z2191 44),Z6104,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z6796 u88 88),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4642 u124 124),(R Z7550 u88 88),(R u15 Z518 15)⟩,⟨Z1496,(R Z5285 u84 84),Z1496,Z1496⟩,⟨(R (R Z2399 u78 78) u102 102),Z6231,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3536,(R Z6957 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z763 15),Z4802,Z7706,(R u15 Z763 15)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5583 u90 90),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6447,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,⟨Z3759,(R Z7093 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4108 u76 76),Z7228,(R u65 Z117 65)⟩,⟨Z1130,(R (R Z4978 u76 76) u90 90),Z1130,Z1130⟩,⟨Z2112,Z5999,Z2112,Z2112⟩,⟨Z3203,Z6699,Z3203,Z3203⟩⟩,⟨⟨Z379,(R Z4398 u90 90),(R Z7404 u88 88),Z379⟩,⟨Z1375,(R Z5167 u78 78),Z1375,Z1375⟩,⟨(R u44 Z2254 44),Z6134,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3372,Z6829,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z619 15),Z4692,Z7591,(R u15 Z619 15)⟩,⟨Z1530,(R (R Z5312 u84 84) u124 124),Z1530,Z1530⟩,⟨(R Z2503 u108 108),Z6290,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3595,Z6984,Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4838,Z7755,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1917,Z5727,Z1917,Z1917⟩,⟨(R u49 Z2929 49),Z6495,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3848,Z7116,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3927,Z7148,(R u1 Z12 1)⟩,⟨(R (R Z966 u84 84) u115 115),(R Z4887 u124 124),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R u38 Z1939 38),Z5831,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2982,Z6547,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z225 65),(R Z4173 u78 78),Z7270,(R u65 Z225 65)⟩,⟨Z1235,(R (R Z5034 u76 76) u124 124),Z1235,Z1235⟩,⟨Z2146,Z6042,Z2146,Z2146⟩,⟨(R u63 Z3238 63),Z6737,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4482,(R Z7500 u88 88),(R u65 Z441 65)⟩,⟨Z1405,(R (R Z5220 u84 84) u124 124),Z1405,Z1405⟩,⟨Z2343,Z6172,Z2343,Z2343⟩,⟨Z3456,Z6890,Z3456,Z3456⟩⟩,⟨⟨Z697,(R Z4747 u76 76),Z7642,Z697⟩,⟨(R Z1654 u88 88),Z5495,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2549 49),(R Z6358 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3647,Z7021,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4022,Z7178,(R u65 Z34 65)⟩,⟨Z1037,(R (R Z4915 u76 76) u78 78),Z1037,Z1037⟩,⟨Z2019,(R Z5862 u124 124),Z2019,Z2019⟩,⟨(R u127 Z3057 127),Z6595,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4248 u84 84) u124 124),(R Z7313 u88 88),(R u86 Z285 86)⟩,⟨Z1291,(R (R Z5066 u78 78) u84 84),Z1291,Z1291⟩,⟨Z2172,Z6076,Z2172,Z2172⟩,⟨(R u127 Z3263 127),Z6766,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z481,Z4538,(R Z7523 u88 88),Z481⟩,⟨Z1452,(R Z5247 u84 84),Z1452,Z1452⟩,⟨(R u38 Z2365 38),Z6204,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3505,Z6920,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z750 79),(R Z4771 u84 84),Z7674,(R u79 Z750 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R Z5541 u90 90),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u113 Z2744 113),Z6408,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3725,Z7058,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4068 u76 76) u90 90),(R Z7209 u88 88),(R u65 Z66 65)⟩,⟨(R u86 Z1112 86),(R (R Z4952 u76 76) u90 90),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u120 Z2066 120),Z5968,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u127 Z3163 127),Z6647,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4364 u124 124),Z7349,(R u79 Z346 79)⟩,⟨Z1307,(R (R Z5114 u78 78) u90 90),Z1307,Z1307⟩,⟨Z2230,Z6112,Z2230,Z2230⟩,⟨Z3320,(R Z6804 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),Z4652,(R Z7563 u88 88),(R u79 Z555 79)⟩,⟨Z1501,(R Z5294 u84 84),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6240 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3557,Z6964,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z767 15),Z4809,Z7714,(R u15 Z767 15)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5630 u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u127 Z2847 127),Z6454,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3763,Z7097,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4120 u76 76),Z7234,(R u65 Z129 65)⟩,⟨Z1153,(R (R Z4989 u76 76) u124 124),Z1153,Z1153⟩,⟨Z2121,Z6007,Z2121,Z2121⟩,⟨Z3214,Z6712,Z3214,Z3214⟩⟩,⟨⟨Z392,(R (R Z4415 u90 90) u124 124),Z7421,Z392⟩,⟨Z1388,(R Z5174 u78 78),Z1388,Z1388⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6139,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3392,Z6841,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z634 15),Z4708,Z7598,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5424 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2510 49),(R Z6296 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3614,Z6991,Z3614,Z3614⟩⟩,⟨⟨(R Z886 u22 22),Z4848,Z7765,(R Z886 u22 22)⟩,⟨(R Z1922 u102 102),Z5738,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2946 113),Z6512,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3860,Z7121,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3978 u78 78),Z7154,(R u65 Z21 65)⟩,⟨Z973,(R Z4892 u124 124),Z973,Z973⟩,⟨(R u38 Z1943 38),Z5838,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2989,Z6556,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z233 65),(R Z4186 u78 78),Z7277,(R u65 Z233 65)⟩,⟨Z1259,(R (R Z5040 u76 76) u124 124),Z1259,Z1259⟩,⟨(R u44 Z2150 44),Z6052,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u127 Z3249 127),Z6747,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4496,(R Z7504 u88 88),(R u65 Z450 65)⟩,⟨Z1409,(R (R Z5224 u84 84) u90 90),Z1409,Z1409⟩,⟨Z2348,Z6184,Z2348,Z2348⟩,⟨Z3463,Z6899,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z732 15),(R Z4753 u78 78),Z7646,(R u15 Z732 15)⟩,⟨Z1659,Z5505,Z1659,Z1659⟩,⟨(R u49 Z2608 49),(R Z6370 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3665,(R Z7039 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4030,Z7187,(R u1 Z38 1)⟩,⟨(R Z1048 u22 22),(R (R Z4922 u76 76) u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2028,Z5902,Z2028,Z2028⟩,⟨(R u44 Z3087 44),Z6604,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z309 15),Z4318,Z7320,(R u15 Z309 15)⟩,⟨Z1295,(R (R (R Z5071 u78 78) u84 84) u124 124),Z1295,Z1295⟩,⟨Z2182,Z6088,Z2182,Z2182⟩,⟨(R u63 Z3268 63),Z6772,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z485,Z4552,(R Z7530 u88 88),Z485⟩,⟨Z1471,(R Z5254 u84 84),Z1471,Z1471⟩,⟨Z2375,Z6210,Z2375,Z2375⟩,⟨Z3510,Z6939,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z754 79),(R Z4777 u84 84),Z7688,(R u79 Z754 79)⟩,⟨(R Z1787 u36 36),(R Z5568 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2775 u22 22) u56 56),Z6416,(R (R Z2775 u22 22) u56 56),(R (R Z2775 u22 22) u56 56)⟩,⟨Z3733,Z7080,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4090 u76 76),Z7215,(R u65 Z70 65)⟩,⟨(R u86 Z1122 86),(R Z4962 u76 76),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u120 Z2076 120),Z5982,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3175,Z6659,Z3175,Z3175⟩⟩,⟨⟨Z359,(R Z4372 u90 90),Z7360,Z359⟩,⟨Z1343,(R (R Z5136 u78 78) u124 124),Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z6120,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3327,Z6811,Z3327,Z3327⟩⟩,⟨⟨(R u44 Z569 44),(R Z4668 u124 124),Z7576,(R u44 Z569 44)⟩,⟨Z1507,(R Z5299 u84 84),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6255,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3566,Z6973,Z3566,Z3566⟩⟩,⟨⟨(R u79 Z794 79),(R Z4819 u90 90),Z7732,(R u79 Z794 79)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5661 u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u120 (R u116 Z2896 116) 120),Z6464,(R u120 (R u116 Z2896 116) 120),(R u120 (R u116 Z2896 116) 120)⟩,⟨Z3774,Z7106,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4136 u78 78) u90 90),Z7241,Z162⟩,⟨Z1174,(R Z5001 u76 76),Z1174,Z1174⟩,⟨Z2134,Z6022,Z2134,Z2134⟩,⟨Z3220,Z6719,Z3220,Z3220⟩⟩,⟨⟨(R Z403 u88 88),Z4422,Z7427,(R Z403 u88 88)⟩,⟨Z1393,(R (R Z5181 u78 78) u124 124),Z1393,Z1393⟩,⟨Z2300,Z6146,Z2300,Z2300⟩,⟨Z3412,Z6856,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z659 79),Z4720,Z7612,(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5432,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2515 49),Z6304,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3618,Z6995,Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4854,Z7801,(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1927 38),Z5749,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2955 113),Z6531,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3868,Z7127,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3996 u90 90),Z7162,(R u65 Z25 65)⟩,⟨Z981,(R Z4899 u124 124),Z981,Z981⟩,⟨Z1998,Z5843,Z1998,Z1998⟩,⟨(R (R (R Z3013 u90 90) u114 114) u124 124),Z6566,(R (R (R Z3013 u90 90) u114 114) u124 124),(R (R (R Z3013 u90 90) u114 114) u124 124)⟩⟩,⟨⟨Z247,(R Z4202 u84 84),Z7289,Z247⟩,⟨Z1280,(R (R Z5045 u76 76) u124 124),Z1280,Z1280⟩,⟨Z2154,Z6062,Z2154,Z2154⟩,⟨(R u127 Z3253 127),Z6752,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z465,Z4510,(R Z7510 u88 88),Z465⟩,⟨Z1413,(R (R Z5230 u84 84) u90 90),Z1413,Z1413⟩,⟨(R u38 Z2356 38),Z6192,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3489,Z6905,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z742 79),(R Z4757 u78 78),Z7653,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5519 u90 90) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6380 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3684,Z7043,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4044 u124 124),Z7195,(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),(R (R Z4926 u76 76) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u38 Z2034 38),Z5955,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u63 Z3127 63),Z6622,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4338,Z7333,(R u79 Z328 79)⟩,⟨Z1299,(R Z5095 u78 78),Z1299,Z1299⟩,⟨(R Z2186 u108 108),Z6098,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 (R u120 Z3292 120) 127),Z6791,(R u127 (R u120 Z3292 120) 127),(R u127 (R u120 Z3292 120) 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4628,(R Z7542 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1482,(R Z5262 u84 84),Z1482,Z1482⟩,⟨(R Z2395 u102 102),Z6226,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3521,(R Z6949 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z759 15),(R Z4783 u84 84),Z7693,(R u15 Z759 15)⟩,⟨(R u100 Z1798 100),(R Z5576 u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u120 (R u86 Z2794 86) 120),Z6434,(R u120 (R u86 Z2794 86) 120),(R u120 (R u86 Z2794 86) 120)⟩,⟨Z3739,(R Z7084 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4098 u76 76),Z7220,(R u1 Z92 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z4972 u76 76) u90 90),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2107,Z5991,Z2107,Z2107⟩,⟨Z3196,Z6671,Z3196,Z3196⟩⟩,⟨⟨Z372,(R Z4380 u90 90),Z7379,Z372⟩,⟨Z1367,(R (R Z5146 u78 78) u124 124),Z1367,Z1367⟩,⟨(R u44 Z2246 44),Z6128,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3353,Z6819,Z3353,Z3353⟩⟩,⟨⟨(R u44 Z583 44),Z4680,Z7587,(R u44 Z583 44)⟩,⟨Z1516,(R (R Z5305 u84 84) u124 124),Z1516,Z1516⟩,⟨Z2478,Z6272,Z2478,Z2478⟩,⟨Z3578,Z6978,Z3578,Z3578⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4825 u90 90),Z7747,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1886,Z5704,Z1886,Z1886⟩,⟨Z2912,Z6487,Z2912,Z2912⟩,⟨Z3823,Z7110,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4144 u78 78),Z7251,(R u100 Z174 100)⟩,⟨(R Z1180 u88 88),(R Z5007 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2138 44),Z6028,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3224,Z6724,Z3224,Z3224⟩⟩,⟨⟨(R u1 Z414 1),Z4444,Z7470,(R u1 Z414 1)⟩,⟨Z1397,(R (R Z5192 u78 78) u124 124),Z1397,Z1397⟩,⟨Z2326,Z6155,Z2326,Z2326⟩,⟨Z3418,Z6867,Z3418,Z3418⟩⟩,⟨⟨Z688,(R Z4736 u76 76),Z7621,Z688⟩,⟨Z1606,Z5460,Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z6318,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3633,Z7002,Z3633,Z3633⟩⟩,⟨⟨Z935,Z4876,Z7828,Z935⟩,⟨(R u38 Z1931 38),Z5819,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2965,Z6536,Z2965,Z2965⟩,⟨Z3876,Z7133,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,Z7144,(R u1 Z6 1)⟩,⟨Z960,Z4882,Z960,Z960⟩,⟨(R u38 Z1936 38),Z5827,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2977,Z6543,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z201 1),(R Z4168 u78 78),Z7264,(R u1 Z201 1)⟩,⟨(R Z1203 u22 22),(R Z5030 u76 76),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨Z2143,Z6035,Z2143,Z2143⟩,⟨(R u63 Z3232 63),(R Z6734 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4468,(R Z7494 u88 88),(R u65 Z434 65)⟩,⟨Z1402,(R Z5215 u84 84),Z1402,Z1402⟩,⟨Z2338,Z6168,Z2338,Z2338⟩,⟨Z3452,Z6885,Z3452,Z3452⟩⟩,⟨⟨Z694,(R Z4743 u76 76),Z7634,Z694⟩,⟨Z1631,Z5488,Z1631,Z1631⟩,⟨(R u49 Z2546 49),(R Z6352 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3642,Z7016,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4008,Z7175,(R u65 Z30 65)⟩,⟨(R Z994 u52 52),(R (R Z4910 u76 76) u78 78),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z2007,Z5856,Z2007,Z2007⟩,⟨(R u63 Z3024 63),Z6579,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4234 u84 84),(R Z7309 u88 88),(R u38 Z262 38)⟩,⟨Z1287,(R (R Z5058 u78 78) u84 84),Z1287,Z1287⟩,⟨Z2169,Z6071,Z2169,Z2169⟩,⟨(R u127 Z3259 127),Z6762,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z476,Z4532,(R Z7515 u88 88),Z476⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5243 u84 84),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u38 Z2362 38),Z6199,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3498,Z6910,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z747 79),(R Z4767 u78 78),Z7669,(R u79 Z747 79)⟩,⟨Z1712,(R Z5531 u90 90),Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z6402,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,Z7052,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4052 u76 76) u78 78),(R Z7206 u88 88),(R u65 Z63 65)⟩,⟨(R u86 Z1109 86),(R (R Z4933 u76 76) u84 84),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u100 Z2063 100),Z5962,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3153 127),Z6631,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4354,Z7344,(R u79 Z341 79)⟩,⟨Z1304,(R (R Z5108 u78 78) u90 90),Z1304,Z1304⟩,⟨(R u44 Z2193 44),Z6106,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3300 127),(R Z6798 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4644 u124 124),(R Z7551 u88 88),(R u15 Z519 15)⟩,⟨Z1497,(R Z5288 u84 84),Z1497,Z1497⟩,⟨(R (R Z2400 u78 78) u102 102),Z6232,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3547,(R Z6958 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u15 Z764 15),Z4806,Z7708,(R u15 Z764 15)⟩,⟨(R u100 Z1848 100),(R (R Z5586 u90 90) u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6448,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,⟨Z3760,(R Z7094 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4114 u76 76) u124 124),Z7229,(R u65 Z126 65)⟩,⟨Z1133,(R Z4980 u76 76),Z1133,Z1133⟩,⟨Z2113,Z6000,Z2113,Z2113⟩,⟨Z3209,Z6700,Z3209,Z3209⟩⟩,⟨⟨Z380,(R Z4400 u90 90),(R Z7409 u88 88),Z380⟩,⟨Z1376,(R Z5168 u78 78),Z1376,Z1376⟩,⟨(R u44 Z2255 44),Z6135,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3375,Z6832,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z620 15),Z4694,Z7593,(R u15 Z620 15)⟩,⟨(R u86 Z1535 86),(R Z5418 u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2504,Z6291,Z2504,Z2504⟩,⟨Z3596,Z6985,Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4843,Z7757,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),Z5728,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),Z6500,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3854,Z7117,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3931,Z7150,(R u1 Z18 1)⟩,⟨(R (R Z967 u84 84) u115 115),Z4888,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R u38 Z1940 38),(R Z5833 u124 124),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2983,Z6548,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z226 65),(R Z4174 u78 78),Z7272,(R u65 Z226 65)⟩,⟨Z1236,(R Z5035 u76 76),Z1236,Z1236⟩,⟨(R u44 Z2147 44),(R Z6046 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3239 63),Z6738,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4484,(R Z7501 u88 88),(R u65 Z446 65)⟩,⟨Z1406,(R Z5221 u84 84),Z1406,Z1406⟩,⟨Z2344,Z6174,Z2344,Z2344⟩,⟨Z3458,Z6891,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4749 u76 76) u124 124),Z7643,(R u15 Z726 15)⟩,⟨Z1655,(R Z5497 u124 124),Z1655,Z1655⟩,⟨(R u49 Z2550 49),(R Z6360 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3649,Z7032,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z35,Z4024,Z7181,Z35⟩,⟨Z1038,(R (R Z4917 u76 76) u78 78),Z1038,Z1038⟩,⟨Z2024,(R Z5864 u124 124),Z2024,Z2024⟩,⟨(R u127 Z3063 127),Z6599,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4250 u84 84),(R Z7316 u88 88),(R (R Z295 u78 78) u102 102)⟩,⟨Z1292,(R (R Z5067 u78 78) u84 84),Z1292,Z1292⟩,⟨Z2179,Z6078,Z2179,Z2179⟩,⟨Z3264,Z6767,Z3264,Z3264⟩⟩,⟨⟨Z482,Z4540,(R Z7524 u88 88),Z482⟩,⟨Z1464,(R Z5251 u84 84),Z1464,Z1464⟩,⟨(R u38 Z2366 38),Z6206,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3506,Z6922,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z751 79),(R Z4772 u84 84),Z7676,(R u79 Z751 79)⟩,⟨Z1765,(R Z5562 u90 90),Z1765,Z1765⟩,⟨(R u113 Z2745 113),Z6410,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3726,Z7066,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4072 u76 76),(R Z7211 u88 88),(R u65 Z67 65)⟩,⟨(R u86 Z1119 86),(R Z4955 u76 76),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z5974 u88 88),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u127 Z3164 127),Z6648,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z349,Z4366,Z7351,Z349⟩,⟨Z1308,(R Z5116 u78 78),Z1308,Z1308⟩,⟨(R Z2236 u108 108),(R Z6114 u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3323,(R Z6805 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z556 79),Z4656,(R Z7566 u88 88),(R u79 Z556 79)⟩,⟨Z1503,(R (R Z5296 u84 84) u124 124),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6242,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3559,Z6969,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z768 15),(R Z4811 u124 124),Z7716,(R u15 Z768 15)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5639,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u127 Z2852 127),Z6455,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3764,Z7098,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4122 u78 78) u84 84),Z7236,(R u65 Z130 65)⟩,⟨Z1154,(R Z4991 u76 76),Z1154,Z1154⟩,⟨Z2130,Z6008,Z2130,Z2130⟩,⟨Z3215,Z6713,Z3215,Z3215⟩⟩,⟨⟨Z394,(R (R Z4416 u90 90) u124 124),Z7423,Z394⟩,⟨Z1389,(R Z5177 u78 78),Z1389,Z1389⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6140,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3393,Z6846,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z656 79),(R Z4714 u124 124),Z7603,(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5425 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z6298,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3615,Z6992,Z3615,Z3615⟩⟩,⟨⟨(R Z887 u22 22),Z4851,Z7768,(R Z887 u22 22)⟩,⟨Z1923,Z5739,Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z6519,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3861,Z7122,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3980 u78 78),Z7156,(R u65 Z22 65)⟩,⟨Z975,Z4893,Z975,Z975⟩,⟨(R u38 Z1944 38),Z5839,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2990,Z6562,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z237 65),(R Z4188 u78 78),Z7279,(R u65 Z237 65)⟩,⟨Z1260,(R Z5041 u76 76),Z1260,Z1260⟩,⟨(R u44 Z2151 44),Z6054,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3250 127),Z6748,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4498,(R Z7505 u88 88),(R u65 Z452 65)⟩,⟨Z1410,(R (R Z5227 u84 84) u90 90),Z1410,Z1410⟩,⟨(R u38 Z2350 38),Z6186,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3465,Z6900,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4754 u78 78) u90 90),Z7648,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5509 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6372 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3670,Z7040,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4034,(R Z7188 u88 88),(R u1 Z39 1)⟩,⟨(R u86 Z1051 86),(R (R (R Z4923 u76 76) u84 84) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2029,Z5911,Z2029,Z2029⟩,⟨(R Z3093 u52 52),Z6607,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u15 Z315 15),Z4322,Z7322,(R u15 Z315 15)⟩,⟨Z1296,(R (R Z5072 u78 78) u84 84),Z1296,Z1296⟩,⟨(R Z2183 u108 108),Z6094,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3270 63),Z6775,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4622,(R Z7532 u88 88),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1478,(R Z5257 u84 84),Z1478,Z1478⟩,⟨Z2377,Z6211,Z2377,Z2377⟩,⟨Z3514,(R Z6946 u88 88),Z3514,Z3514⟩⟩,⟨⟨(R u79 Z755 79),(R Z4778 u84 84),Z7689,(R u79 Z755 79)⟩,⟨(R Z1788 u36 36),(R (R Z5570 u90 90) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 Z2781 120),Z6418,(R u120 Z2781 120),(R u120 Z2781 120)⟩,⟨Z3735,Z7081,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4092 u76 76),Z7216,(R u65 Z71 65)⟩,⟨(R (R u86 Z1123 86) u88 88),(R (R Z4964 u76 76) u124 124),(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2083,Z5984,Z2083,Z2083⟩,⟨Z3177,Z6660,Z3177,Z3177⟩⟩,⟨⟨Z365,(R Z4374 u90 90),Z7368,Z365⟩,⟨Z1363,(R Z5137 u78 78),Z1363,Z1363⟩,⟨Z2241,Z6122,Z2241,Z2241⟩,⟨Z3328,Z6816,Z3328,Z3328⟩⟩,⟨⟨Z579,Z4672,Z7577,Z579⟩,⟨Z1510,(R (R Z5301 u84 84) u124 124),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6256,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3572,Z6974,Z3572,Z3572⟩⟩,⟨⟨Z811,(R Z4820 u90 90),Z7741,Z811⟩,⟨(R (R u100 Z1866 100) u108 108),Z5662,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u120 (R u116 Z2897 116) 120),Z6468,(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩,⟨Z3810,Z7107,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4138 u78 78),Z7247,(R Z163 u36 36)⟩,⟨(R Z1176 u88 88),(R Z5004 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,Z6023,Z2135,Z2135⟩,⟨Z3221,Z6720,Z3221,Z3221⟩⟩,⟨⟨(R Z404 u88 88),Z4424,Z7433,(R Z404 u88 88)⟩,⟨Z1394,(R Z5183 u78 78),Z1394,Z1394⟩,⟨Z2317,Z6147,Z2317,Z2317⟩,⟨Z3413,Z6861,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z660 79),(R Z4732 u124 124),Z7614,(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5450,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2522 49),Z6306,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3619,Z6997,Z3619,Z3619⟩⟩,⟨⟨Z917,Z4855,Z7813,Z917⟩,⟨(R u38 Z1928 38),(R Z5752 u124 124),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2956 113),Z6532,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3873,Z7129,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,Z7168,(R u65 Z26 65)⟩,⟨Z982,Z4900,Z982,Z982⟩,⟨Z2001,(R Z5848 u124 124),Z2001,Z2001⟩,⟨(R (R (R Z3015 u90 90) u114 114) u124 124),Z6567,(R (R (R Z3015 u90 90) u114 114) u124 124),(R (R (R Z3015 u90 90) u114 114) u124 124)⟩⟩,⟨⟨Z249,(R Z4206 u84 84),(R Z7293 u88 88),Z249⟩,⟨(R Z1282 u90 90),(R Z5046 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2155,Z6063,Z2155,Z2155⟩,⟨(R u127 Z3254 127),Z6754,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z470,Z4512,(R Z7511 u88 88),Z470⟩,⟨Z1414,(R (R Z5231 u84 84) u90 90),Z1414,Z1414⟩,⟨(R u38 Z2357 38),Z6194,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3491,Z6906,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z743 79),(R Z4761 u78 78),Z7658,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5521 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6388 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,Z7044,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R Z7202 u88 88),(R u1 Z43 1)⟩,⟨(R u86 Z1059 86),(R (R Z4929 u76 76) u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2039,Z5958,Z2039,Z2039⟩,⟨(R u63 Z3128 63),Z6623,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4342,Z7335,(R u79 Z331 79)⟩,⟨Z1300,(R Z5098 u78 78),Z1300,Z1300⟩,⟨Z2187,Z6099,Z2187,Z2187⟩,⟨(R u127 Z3293 127),(R Z6793 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4630,(R Z7544 u88 88),(R (R Z510 u78 78) u90 90)⟩,⟨Z1491,(R Z5264 u84 84),Z1491,Z1491⟩,⟨(R (R Z2396 u78 78) u102 102),Z6227,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3522,(R Z6951 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z760 15),(R Z4799 u90 90),Z7695,(R u15 Z760 15)⟩,⟨(R u100 Z1800 100),(R Z5577 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2806,Z6435,Z2806,Z2806⟩,⟨Z3741,(R Z7085 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4100 u76 76),Z7223,(R u1 Z104 1)⟩,⟨(R u86 Z1127 86),(R (R Z4973 u76 76) u90 90),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2108,Z5992,Z2108,Z2108⟩,⟨Z3197,Z6672,Z3197,Z3197⟩⟩,⟨⟨Z374,(R Z4390 u90 90),Z7381,Z374⟩,⟨Z1369,(R Z5147 u78 78),Z1369,Z1369⟩,⟨(R u44 Z2248 44),Z6130,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3355,Z6821,Z3355,Z3355⟩⟩,⟨⟨(R u44 Z585 44),(R Z4686 u124 124),Z7588,(R u44 Z585 44)⟩,⟨Z1519,(R Z5306 u84 84),Z1519,Z1519⟩,⟨Z2495,Z6280,Z2495,Z2495⟩,⟨Z3579,Z6980,Z3579,Z3579⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4827,Z7750,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R Z5707 u124 124),Z1897,Z1897⟩,⟨(R u49 Z2914 49),Z6488,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3830,Z7111,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4146 u78 78),Z7253,(R u100 Z180 100)⟩,⟨Z1187,(R Z5008 u76 76),Z1187,Z1187⟩,⟨(R u44 Z2139 44),Z6030,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3225,Z6727,Z3225,Z3225⟩⟩,⟨⟨(R u1 Z415 1),Z4450,Z7488,(R u1 Z415 1)⟩,⟨Z1398,(R (R Z5208 u84 84) u90 90),Z1398,Z1398⟩,⟨Z2327,Z6162,Z2327,Z2327⟩,⟨Z3420,Z6868,Z3420,Z3420⟩⟩,⟨⟨Z689,(R (R Z4737 u76 76) u90 90),Z7622,Z689⟩,⟨Z1617,(R Z5462 u124 124),Z1617,Z1617⟩,⟨(R u113 Z2536 113),Z6327,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3635,Z7009,Z3635,Z3635⟩⟩,⟨⟨Z938,Z4877,Z7829,Z938⟩,⟨(R u38 Z1932 38),Z5822,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2966,Z6538,Z2966,Z2966⟩,⟨Z3878,Z7135,Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30618 ok30618)
